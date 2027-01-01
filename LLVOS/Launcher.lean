module

public import LLVOS.Control.Specialize
public import LLVOS.Input

public section

/-! The launcher accepts only canonical numeric images. Recheck
    both the control-flow graph and the rank protocol before JIT entry. -/

namespace LLVOS.Launcher

@[export llvos_configure_args]
def configure (image : String) (placement hostLimit disabled : Option String) (args : Array String) : String :=
  let result : Except String String := do
    let t ← Control.Template.decode image
    match ← (Input.template t {}).prepare args placement hostLimit disabled with
    | .llo p => return p.encode
    | .control p none => return p.code.encode
    | .control _ (some i) => return i.encode
    | .llvm _ => throw "expected a distributed program"
  match result with
  | .ok s => s
  | .error e => "error: " ++ e

@[export llvos_specialize]
def specialize (image domains : String) (size rank : UInt32) (budget : UInt64) : String :=
  let bound := image.startsWith "{\"binding\":"
  if !bound && !image.startsWith "{\"control\":" then specializeImage image domains size rank budget else
  let result : Except String String := do
    let p ← if bound then Control.Invocation.decode image else Control.Checked.decode image
    let hosts : Array Nat ← Lean.fromJson? (← Lean.Json.parse domains)
    unless p.program.needsDomains == !hosts.isEmpty do throw "inconsistent shared-memory flag"
    Control.emit p size.toNat rank.toNat hosts (some budget.toNat)
  match result with
  | .ok ir => ir
  | .error e => "error: " ++ e

end LLVOS.Launcher
