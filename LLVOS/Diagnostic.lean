module

public import Lean.Data.Json.FromToJson.Basic

@[expose] public section

namespace LLVOS

/-- Version 1 of the source checker interface. The wire names are independent
    of the English text and of Lean's constructor spelling. -/
inductive DiagnosticCode where
  | syntaxError | invalidIdentifier | invalidNumber | duplicateName | unknownWorker
  | unknownInstruction | malformedInstruction | invalidArgument | invalidTarget
  | invalidReference | consumedName | unknownTicket | alreadyWaited
  | typeMismatch | targetMismatch | windowRight | windowMode | invalidRange
  | loanConflict | uncommittedEpoch | resourceState
  | unjoinedOperation | unclosedWindow | unreleasedAllocation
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
  | .invalidTarget => "invalid-target"
  | .invalidReference => "invalid-reference"
  | .consumedName => "consumed-name"
  | .unknownTicket => "unknown-ticket"
  | .alreadyWaited => "already-waited"
  | .typeMismatch => "type-mismatch"
  | .targetMismatch => "target-mismatch"
  | .windowRight => "window-right"
  | .windowMode => "window-mode"
  | .invalidRange => "invalid-range"
  | .loanConflict => "loan-conflict"
  | .uncommittedEpoch => "uncommitted-epoch"
  | .resourceState => "resource-state"
  | .unjoinedOperation => "unjoined-operation"
  | .unclosedWindow => "unclosed-window"
  | .unreleasedAllocation => "unreleased-allocation"
  | .inputError => "input-error"
  | .usageError => "usage-error"

structure Diagnostic where
  code : DiagnosticCode
  reason : String
  names : List String := []
  suggestion : Option String := none
  first : Option String := none
  line : Option Nat := none
  deriving Repr

def diagnostic (code : DiagnosticCode) (reason : String) (names : List String := [])
    (suggestion first : Option String := none) : Diagnostic :=
  { code, reason, names := names.filter (·.startsWith "%"), suggestion, first }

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
    d.suggestion.toList.map (fun s => ("suggestion", toJson s)) ++
    d.first.toList.map (fun s => ("first", toJson s))

/-- Only shutdown can report more than one problem. Plain output keeps
    reporting the first one. -/
structure Diagnostics where
  primary : Diagnostic
  others : List Diagnostic := []
  deriving Repr

def Diagnostic.single (d : Diagnostic) : Diagnostics := { primary := d }

instance : ToString Diagnostics := ⟨fun ds => toString ds.primary⟩

end LLVOS
