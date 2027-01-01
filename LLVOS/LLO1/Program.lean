module

public import LLVOS.ABI
public import LLVOS.SSA.Parse
public import LLVOS.SSA.Emit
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

def Image.encode (im : Image) : String :=
  (Json.mkObj [("generation", toJson ABI.generation), ("image", toJson ABI.image),
    ("program", toJson im)]).compress

def Image.decode (text : String) : Except String Image := do
  let obj ← Json.parse text
  unless (← obj.getObjValAs? Nat "generation") == ABI.generation &&
      (← obj.getObjValAs? Nat "image") == ABI.image do
    throw "unsupported LLO generation or Image version"
  let im ← obj.getObjValAs? Image "program"
  unless im.encode == text do throw "noncanonical Image"
  return im

/-- Source locations are diagnostic only and do not participate in Image identity. -/
structure Locations where
  header : Nat := 0
  body : Array Nat := #[]

structure Source where
  image : Image
  locations : List (String × Locations) := []

/-- Registers in these single-block functions are local and densely numbered.
    A kernel starts with index, length and the pre-launch value at index.
    A scalar function starts with just its i64 argument. -/
inductive Expr where
  | binary (op : SSA.Binary) (x y : SSA.Value)
  | call (fn : Nat) (x : SSA.Value)
  | old
  deriving Inhabited

structure Function where
  name : String
  body : Array Expr
  result : SSA.Value
  deriving Inhabited

inductive Count where
  | fixed (n : Nat)
  | size
  | argument (i : Nat)

inductive Action where
  | alloc (n initial : SSA.Value)
  | launch (kernel owner : Nat)
  | wait (ticket : Nat)
  | load (owner : Nat) (index : SSA.Value)
  | release (owner : Nat)
  | ret (value : Option SSA.Value)

/-- Action positions name their (optional) SSA results. Entry scalars
    occupy the first registers, then MPI size, then one slot per action. -/
structure Program where
  entry : String
  parameters : Array String
  count : Count
  functions : Array Function
  kernels : Array Function
  actions : Array Action

def Program.returnsValue (p : Program) : Bool :=
  p.actions.back? matches some (.ret (some _))

def Program.bind (p : Program) (size : Nat) (args : List String) :
    Except String (Nat × Array UInt64) := do
  unless 0 < size && size < 2^31 do throw "invalid MPI size"
  let mut values := #[]
  let mut todo := args
  for name in p.parameters do
    let key := (name.drop 1).toString ++ "="
    let [arg] := todo.filter (·.startsWith key) | throw s!"expected one argument {key}VALUE"
    let v ← (SSA.Text.literal 64 (arg.drop key.length).toString).mapError toString
    values := values.push v
    todo := todo.erase arg
  unless todo.isEmpty do throw s!"unexpected argument {todo.headD ""}"
  let n := match p.count with
    | .size => size
    | .fixed k => k
    | .argument i => values[i]!.toNat
  unless 0 < n && n < 2^31 do throw "invalid logical process count"
  return (n, values.push size.toUInt64)

end LLVOS.LLO1
