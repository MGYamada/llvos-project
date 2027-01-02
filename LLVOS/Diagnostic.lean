module

public import Lean.Data.Json.FromToJson.Basic

@[expose] public section

namespace LLVOS

/-- Version 1 of the source checker interface. The wire names are independent
    of the English text and of Lean's constructor spelling. -/
inductive DiagnosticCode where
  | syntaxError | invalidIdentifier | invalidNumber | duplicateName | unknownWorker
  | unknownInstruction | malformedInstruction | invalidArgument
  | invalidReference | consumedName | unknownTicket | alreadyWaited
  | typeMismatch | invalidRange
  | loanConflict | resourceState
  | unjoinedOperation | unreleasedAllocation
  | inputError | usageError
  deriving Repr

def DiagnosticCode.key : DiagnosticCode → String
  | .syntaxError => "syntax"
  | .invalidIdentifier => "invalid-identifier"
  | .invalidNumber => "invalid-number"
  | .duplicateName => "duplicate-name"
  | .unknownWorker => "unknown-worker"
  | .unknownInstruction => "unknown-instruction"
  | .malformedInstruction => "malformed-instruction"
  | .invalidArgument => "invalid-argument"
  | .invalidReference => "invalid-reference"
  | .consumedName => "consumed-name"
  | .unknownTicket => "unknown-ticket"
  | .alreadyWaited => "already-waited"
  | .typeMismatch => "type-mismatch"
  | .invalidRange => "invalid-range"
  | .loanConflict => "loan-conflict"
  | .resourceState => "resource-state"
  | .unjoinedOperation => "unjoined-operation"
  | .unreleasedAllocation => "unreleased-allocation"
  | .inputError => "input-error"
  | .usageError => "usage-error"

structure Diagnostic where
  code : DiagnosticCode
  reason : String
  names : List String := []
  suggestion : Option String := none
  line : Option Nat := none
  deriving Repr

def diagnostic (code : DiagnosticCode) (reason : String) (names : List String := [])
    (suggestion : Option String := none) : Diagnostic :=
  { code, reason, names := names.filter (·.startsWith "%"), suggestion }

/-- Keep the full plain message available to JSON clients. A suggestion can
    explain a repair even when there is no single statement to insert. -/
def Diagnostic.message (d : Diagnostic) : String :=
  match d.suggestion with
  | none => d.reason
  | some tip => s!"{d.reason}. {tip}"

def Diagnostic.onLine (d : Diagnostic) (n : Nat) : Diagnostic := { d with line := some n }

instance : ToString Diagnostic where
  toString d := match d.line with
    | some n => s!"line {n}: {d.message}"
    | none => d.message

open Lean in
instance : ToJson Diagnostic where
  toJson d := Json.mkObj <|
    [("code", toJson d.code.key), ("line", toJson d.line), ("names", toJson d.names),
     ("message", toJson d.message)] ++
    d.suggestion.toList.map (fun s => ("suggestion", toJson s))

end LLVOS
