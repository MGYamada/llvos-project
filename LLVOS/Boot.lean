module

public import LLVOS.Parser

public section

namespace LLVOS.Control
open Lean

/-- Scalar boot parameters have the same types as SSA controls.
    Only an i64 can also serve as an allocation extent. -/
structure Parameter where
  name : String
  type : String := "i64"
  deriving FromJson, ToJson, Inhabited

@[expose] def Parameter.maximum : Nat := 2^60 - 1
@[expose] def Parameter.register : Nat := 3

def Parameter.bits (p : Parameter) : Nat := (decimalNat? (p.type.drop 1).toString).getD 0

def Parameter.float? (p : Parameter) : Option ScalarType :=
  match p.type with
  | "f32" => some .f32
  | "f64" => some .f64
  | _ => none

def Parameter.check (p : Parameter) : Except Diagnostic Unit := do
  unless p.float?.isSome || (SSA.validWidth p.bits && p.type == s!"i{p.bits}") do
    throw <| diagnostic .typeMismatch s!"@boot parameter %{p.name} must be i1..i64, f32 or f64, got {p.type}" ["%" ++ p.name]
  Parser.parameterName ("%" ++ p.name)

def Parameter.legacy (params : Array Parameter) : Bool :=
  params.size == 1 && params[0]?.any (·.type == "i64")

def Parameter.hint (p : Parameter) (minimum : Nat) : Option String :=
  if p.float?.isSome then
    some s!"Use --llvos-arg={p.name}=VALUE with a decimal or an exact {p.type} bit literal"
  else
  let limit := if minimum > 0 then maximum else 2^p.bits - 1
  let boolean := if p.bits == 1 then " or true/false" else ""
  some s!"Use --llvos-arg={p.name}=VALUE with a decimal integer in {minimum}..{limit}{boolean}"

end LLVOS.Control
