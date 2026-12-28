module

public import LLVOS.Control.Specialize

public section

/-! The ABI 9 launcher accepts only canonical numeric images. Recheck
    both the control-flow graph and the rank protocol before JIT entry. -/

namespace LLVOS.Launcher

@[export llvos_configure]
def configure (image : String) (placement hostLimit disabled : Option String) : String :=
  if !image.startsWith "{\"control\":" then configureImage image placement hostLimit disabled else
  let result := do
    let p ← Control.Checked.decode image
    let code ← p.code.configure placement hostLimit disabled
    return code.encode
  match result with
  | .ok s => s
  | .error e => "error: " ++ e

@[export llvos_specialize]
def specialize (image domains : String) (size rank : UInt32) (budget : UInt64) : String :=
  if !image.startsWith "{\"control\":" then specializeImage image domains size rank budget else
  let result : Except String String := do
    let p ← Control.Checked.decode image
    let hosts : Array Nat ← Lean.fromJson? (← Lean.Json.parse domains)
    unless p.program.needsDomains == !hosts.isEmpty do throw "inconsistent shared-memory flag"
    Control.emit p size.toNat rank.toNat hosts (some budget.toNat)
  match result with
  | .ok ir => ir
  | .error e => "error: " ++ e

end LLVOS.Launcher
