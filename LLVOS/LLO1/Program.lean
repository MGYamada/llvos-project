module

public import LLVOS.ABI
public import LLVOS.SSA.Parse
public import LLVOS.SSA.Emit
public import LLVOS.LLO1.Intrinsic
public import Lean.Data.Json

@[expose] public section

namespace LLVOS.LLO1
open Lean

/-- An Image stores the selected definition and the definitions needed for
    checking it. Tokens, never executable LLVM text, cross this boundary.
    Decoding goes through the same checker as a new source module. -/
structure Definition where
  header : List String
  body : Array (List String)
  deriving FromJson, ToJson, Inhabited

structure Image where
  entry : Definition
  kernels : Array Definition
  functions : Array Definition
  deriving FromJson, ToJson

def Definition.name (d : Definition) : String := d.header[2]?.getD ""

/-- Compute the selected entry's transitive closure before assigning kernel
    and function indices. Canonical ordering keeps library order out of the
    execution identity. All uses are resolved again by the typed checker. -/
def Image.select (im : Image) : Image × List (String × String) := Id.run do
  let defs := #[im.entry] ++ im.kernels ++ im.functions
  let mut used := [im.entry.name]
  let mut queue := #[im.entry]
  for i in [:defs.size] do
    let some d := queue[i]? | break
    for ws in d.body do
      let some name := (match ws with
        | _ :: "=" :: "call" :: _ :: fn :: _ => some fn
        | _ :: "=" :: "launch" :: fn :: _ => some fn
        | _ => none) | continue
      if !used.contains name then
        if let some dep := defs.find? (·.name == name) then
          used := name :: used
          queue := queue.push dep
  -- LLVM disambiguates local symbols with suffixes in linker input order.
  -- Assign private names in first-use order in the selected call graph,
  -- independently of those suffixes and of unreachable helper definitions.
  let locals := (queue.map Definition.name).filter (·.startsWith "@llo.private.")
  let names := (locals.mapIdx fun i n => (n, s!"@llo.private.{i}")).toList
  let rename := fun (n : String) => (names.lookup n).getD n
  let update := fun (d : Definition) =>
    if names.isEmpty then d else {header := d.header.map rename, body := d.body.map (·.map rename)}
  let keep := fun (ds : Array Definition) =>
    ((ds.filter (fun d => used.contains d.name)).map update).qsort (fun a b => a.name < b.name)
  return (⟨update im.entry, keep im.kernels, keep im.functions⟩, names)

def Image.encode (im : Image) : String :=
  (Json.mkObj [("format", toJson ABI.imageFormat), ("generation", toJson ABI.generation), ("image", toJson ABI.image),
    ("program", toJson im)]).compress

def Image.decode (text : String) : Except String Image := do
  let obj ← Json.parse text
  unless (← obj.getObjValAs? String "format") == ABI.imageFormat do throw "invalid Image format"
  unless (← obj.getObjValAs? Nat "generation") == ABI.generation &&
      (← obj.getObjValAs? Nat "image") == ABI.image do
    throw "unsupported LLO generation or Image version"
  let im ← obj.getObjValAs? Image "program"
  unless im.select.1.encode == text do throw "noncanonical Image"
  return im

def Image.decodeBytes (bytes : ByteArray) : Except String Image := do
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8 in Image"
  Image.decode text

/-- Source locations are diagnostic only and do not participate in Image identity. -/
structure Locations where
  header : Nat := 0
  body : Array Nat := #[]

structure Source where
  image : Image
  locations : List (String × Locations) := []

open SSA (Ty Value)
open ABI (Access Fault)

def typeTag : Ty → Nat
  | .int b => b
  | .fp t => if t == .f32 then ABI.floatTag else ABI.doubleTag

def elementType : Ty → Bool
  | .int b => [8, 16, 32, 64].contains b
  | .fp t => t.isFloat

def bitsFor : Ty → Nat
  | .int b => b
  | .fp t => 8 * t.bytes

def format : Ty → UInt64 → String
  | .int _, w => toString w
  | .fp t, w => t.format w

def literal (ty : Ty) (s : String) : Except Diagnostic UInt64 :=
  match ty with
  | .int b => SSA.Text.literal b s
  | .fp t => Parser.llvmFloatLiteral t s

structure Param where
  name : String
  ty : Ty
  access : Access := .scalar
  deriving Inhabited, Repr

structure Signature where
  name : String
  params : Array Param
  results : Array Ty
  deriving Inhabited

inductive Count where
  | fixed (n : Nat)
  | size
  | argument (i : Nat)
  deriving Inhabited

inductive Kind where
  | entry | kernel | helper
  deriving Inhabited, DecidableEq

/-- Scalar code is shared by the three kinds of function. Extra operations
    have explicit types and operands for the same SSA dominance check. -/
inductive Expr where
  | pureOp (op : SSA.Expr)
  | division (signed rem : Bool) (width : Nat) (x y : Value)
  | intToFP (signed : Bool) (width : Nat) (ty : ScalarType) (v : Value)
  | call (fn : Nat) (ty : Ty) (args : Array (Ty × Value))
  deriving Inhabited

def Expr.ty : Expr → Ty
  | .pureOp e => e.ty
  | .division _ _ b .. => .int b
  | .intToFP _ _ t _ => .fp t
  | .call _ t _ => t

def Expr.uses : Expr → List (Ty × Value)
  | .pureOp e => e.uses
  | .division _ _ b x y => [(.int b, x), (.int b, y)]
  | .intToFP _ b _ x => [(.int b, x)]
  | .call _ _ args => args.toList

inductive Argument where
  | scalar (ty : Ty) (v : Value)
  | slice (id : Nat) (ty : Ty) (access : Access)
  deriving Inhabited

inductive Action where
  | calc (dst : Nat) (expr : Expr)
  /-- Each result occupies one scalar slot, starting at dst. -/
  | intrinsic (dst : Nat) (fn : Intrinsic.Call)
  | load (dst : Nat) (ty : Ty) (owner : Nat) (index : Value)
  | alloc (dst : Nat) (ty : Ty) (n initial : Value)
  | split (left right owner : Nat) (cut : Value)
  | merge (dst left right : Nat)
  | launch (dst kernel : Nat) (args : Array Argument)
  | wait (ticket : Nat)
  | release (owner : Nat)
  deriving Inhabited

def Action.uses : Action → List (Ty × Value)
  | .calc _ e => e.uses
  | .intrinsic _ fn => fn.args.toList
  | .load _ _ _ i | .split _ _ _ i => [(.int 64, i)]
  | .alloc _ ty n v => [(.int 64, n), (ty, v)]
  | .launch _ _ args => args.toList.filterMap fun a => match a with
    | .scalar t v => some (t, v)
    | .slice .. => none
  | _ => []

/-- The source of every linear phi is a register, never a constant. -/
structure Move where
  dst : Nat
  ticket : Bool
  inputs : List (Nat × Nat)
  deriving Inhabited

structure Block where
  phis : Array SSA.Phi
  moves : Array Move
  body : Array Action
  exit : SSA.Exit
  returns : Array (Ty × Value)
  /-- Diagnostic locations only. Images omit source positions. -/
  lines : Array Nat := #[]
  deriving Inhabited

/-- Formal i is a scalar register or the length of slice i. Slice and
    ticket handles are kept separate and cannot be used as integers. -/
structure Function extends Signature where
  slots : Nat
  blocks : Array Block
  deriving Inhabited

structure Program where
  entry : Function
  count : Count
  functions : Array Function
  kernels : Array Function

structure Inputs where
  processes : Nat
  values : Array UInt64
  arrays : Array (Option (Array UInt64))

def listValues (ty : Ty) (s : String) : Except String (Array UInt64) := do
  unless s.startsWith "[" && s.endsWith "]" do throw "expected an array [v1,v2,...]"
  let body := ((s.drop 1).dropEnd 1).trimAscii.toString
  if body.isEmpty then return #[]
  (body.splitOn ",").toArray.mapM fun x =>
    (literal ty x.trimAscii.toString).mapError toString

/-- A whole array carries its values here. A length by itself describes
    external buffers supplied separately by the native caller. -/
def Program.inputs (p : Program) (size : Nat) (args : List String) :
    Except String Inputs := do
  unless 0 < size && size < 2^31 do throw "invalid MPI size"
  let mut values := #[]
  let mut arrays := #[]
  let mut todo := args
  for param in p.entry.params do
    let key := (param.name.drop 1).toString ++ "="
    let [arg] := todo.filter (·.startsWith key) | throw s!"expected one argument {key}VALUE"
    let raw := (arg.drop key.length).toString
    if param.access != .scalar && raw.startsWith "[" then
      let xs ← listValues param.ty raw
      arrays := arrays.push (some xs)
      values := values.push xs.size.toUInt64
    else
      let v ← if param.access == .scalar then (literal param.ty raw).mapError toString
        else do
          let max := 2^63 / (bitsFor param.ty / 8) - 1
          pure (← (Parser.number raw max).mapError toString).toUInt64
      arrays := arrays.push none
      values := values.push v
    todo := todo.erase arg
  unless todo.isEmpty do throw s!"unexpected argument {todo.headD ""}"
  let n := match p.count with
    | .size => size
    | .fixed k => k
    | .argument i => values[i]!.toNat
  unless 0 < n && n < 2^31 do throw "invalid logical process count"
  return ⟨n, values.push size.toUInt64, arrays⟩

def Program.bind (p : Program) (size : Nat) (args : List String) :
    Except String (Nat × Array UInt64) := do
  let inputs ← p.inputs size args
  return (inputs.processes, inputs.values)

end LLVOS.LLO1
