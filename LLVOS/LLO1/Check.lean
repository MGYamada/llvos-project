module

public import LLVOS.LLO1.Linear

public section

namespace LLVOS.LLO1
open SSA (Ty Value)

private def asDiagnostic (e : Except String α) : Except Diagnostic α :=
  e.mapError fun msg => diagnostic .typeMismatch msg

/-- Only scalar names are entered into SSA.Defs. A pointer, borrowed slice
    or ticket can never satisfy an integer operand, including in a phi. -/
private def definitions (f : Function) (kind : Kind) : Except Diagnostic SSA.Defs := do
  let mut defs := Array.replicate f.slots none
  for p in f.params, i in [:f.params.size] do
    let ty := if p.access == .scalar then p.ty else Ty.int 64
    defs ← asDiagnostic (SSA.define defs i ty 0 0)
  if kind != .helper then defs ← asDiagnostic (SSA.define defs f.params.size (.int 64) 0 0)
  for b in f.blocks, i in [:f.blocks.size] do
    for p in b.phis do defs ← asDiagnostic (SSA.define defs p.dst p.ty i 0)
    for a in b.body, j in [1:b.body.size+1] do
      match a with
      | .calc dst e => defs ← asDiagnostic (SSA.define defs dst e.ty i j)
      | .intrinsic dst fn =>
        for ty in fn.results, k in [:fn.results.size] do
          defs ← asDiagnostic (SSA.define defs (dst+k) ty i j)
      | .load dst ty .. => defs ← asDiagnostic (SSA.define defs dst ty i j)
      | _ => pure ()
  return defs

private def availableAtStartup (known : Array Bool) : Value → Bool
  | .lit _ => true
  | .reg i => known[i]?.getD false

private def operands (f : Function) (kind : Kind) (rows : Array Positions) (idx : SSA.Index)
    (defs : SSA.Defs) : Except Diagnostic Unit := do
  let mut known := Array.replicate f.slots false
  if kind == .entry then
    for x in [:f.params.size+1] do known := known.set! x true
  for i in idx.order do
    let b := f.blocks[i]!
    let term := rows[i]!.term
    let validInputs := SSA.matchesPreds idx i
    for m in b.moves do
      unless validInputs (m.inputs.map Prod.fst) &&
          m.inputs.all (fun (j, x) => m.inputs.lookup j == some x) do
        throw <| failAt term "linear phi inputs must match predecessor edges"
    for p in b.phis do
      unless validInputs (p.inputs.toList.map Prod.fst) do
        throw <| failAt term "phi inputs must match predecessor edges"
      unless SSA.phiAvailable defs idx (fun j => f.blocks[j]!.body.size + 1) p do
        throw <| failAt term "invalid phi input type, value or dominance"
      if p.inputs.all (·.2 == p.inputs[0]!.2) && availableAtStartup known p.inputs[0]!.2 then
        known := known.set! p.dst true
    for a in b.body, k in [1:b.body.size+1] do
      let row := rows[i]!.body[k-1]!
      for (ty, v) in a.uses do
        if let .error msg := SSA.use defs idx i k ty v then
          if let .calc _ (.pureOp (.binary op bits _ count)) := a then
            if [.shl, .lshr, .ashr].contains op && count == v then
              throw <| (diagnostic .typeMismatch s!"{op.mnemonic}: {msg}" []
                (some s!"Define an i{bits} shift count from 0 through {bits-1} before this use")).onLine row
          throw <| (diagnostic .typeMismatch msg).onLine row
      match a with
      | .load _ ty owner _ =>
        if kind == .kernel then
          let some p := f.params[owner]? | throw <| failAt row "invalid kernel load"
          unless p.ty == ty && (p.access == .read || p.access == .mut) do
            throw <| failAt row "load requires a readable slice of the same element type"
      | .calc dst e =>
        known := known.set! dst (e.uses.all fun (_, x) => availableAtStartup known x)
      | .intrinsic dst fn =>
        let ready := fn.args.all fun (_, x) => availableAtStartup known x
        for k in [:fn.results.size] do known := known.set! (dst+k) ready
      | .alloc _ _ n _ =>
        unless availableAtStartup known n do throw <| failAt row "allocation length must be known at startup"
      | _ => pure ()
    for (ty, v) in b.exit.uses ++ b.returns.toList do
      (asDiagnostic (SSA.use defs idx i (b.body.size+1) ty v)).mapError (·.onLine term)
    if let .switch _ _ _ cases := b.exit then
      unless (cases.toList.map Prod.fst).Nodup do throw <| failAt term "duplicate switch case"

private def validate (f : Function) (kind : Kind) (rows : Array Positions) : Except Diagnostic Unit := do
  let graph := f.blocks.map (·.exit)
  let idx ← asDiagnostic (SSA.index graph)
  let defs ← definitions f kind
  operands f kind rows idx defs
  if kind == .entry then Linear.validate f rows idx defs

private def checkCalls (functions : Array Function) : Except Diagnostic Unit := do
  -- Acyclic calls bound the native call stack independently of loop fuel.
  let callees := functions.map fun f => f.blocks.flatMap fun b => b.body.filterMap fun a =>
    match a with
    | .calc _ (.call j ..) => some j
    | _ => none
  let mut done := Array.replicate functions.size false
  for _ in [:functions.size] do
    let mut changed := false
    for calls in callees, i in [:functions.size] do
      if done[i]! then continue
      if calls.all (fun j => done[j]!) then
        done := done.set! i true
        changed := true
    if !changed then break
  if let some first := done.findIdx? (!·) then
    -- A caller may depend on a cycle without being part of it. Follow
    -- unresolved edges far enough to enter the cycle before naming it.
    let mut i := first
    for _ in [:functions.size] do
      i := (callees[i]!.find? (fun j => !done[j]!)).getD i
    throw <| diagnostic .invalidReference s!"recursive calculation function {functions[i]!.name}"

def check (source : Source) : Except Diagnostic Program := do
  let im := source.image
  let loc := fun (d : Definition) => (source.locations.lookup (d.header[2]?.getD "")).getD {}
  let getSig := fun d kind => (signature d kind).mapError (·.onLine (loc d).header)
  let (entry, count) ← getSig im.entry .entry
  let fs ← im.functions.mapM fun d => Prod.fst <$> getSig d .helper
  let ks ← im.kernels.mapM fun d => Prod.fst <$> getSig d .kernel
  unless ((#[entry] ++ fs ++ ks).toList.map Signature.name).Nodup do
    throw <| diagnostic .duplicateName "duplicate definition"
  let checkOne := fun d kind sig => do
    let (f, positions) ← parseBody d (loc d) kind sig fs ks
    validate f kind positions
    return f
  let functions ← (im.functions.zip fs).mapM fun (d, sig) => checkOne d .helper sig
  checkCalls functions
  let kernels ← (im.kernels.zip ks).mapM fun (d, sig) => checkOne d .kernel sig
  return ⟨← checkOne im.entry .entry entry, count, functions, kernels⟩

end LLVOS.LLO1
