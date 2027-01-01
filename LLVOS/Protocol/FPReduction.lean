module

public import LLVOS.Protocol.Reduction

@[expose] public section

namespace LLVOS.Protocol.Native

variable {S : FinSystem} {n : Nat}
variable {plan : Plan S n} {inputs : Inputs} {actual : Fin n → Trace}

private theorem field_eq_map {field : List Element} {pids : List Nat} {src : Nat}
    (keys : field.map Prod.fst = pids)
    (values : ∀ x ∈ field, inputs.lookup src x.1 = some x.2) :
    field = pids.map fun pid => (pid, valueAt inputs src pid) := by
  rw [← keys, List.map_map]
  conv => lhs; rw [← List.map_id field]
  apply List.map_congr_left
  intro x hx
  simp [valueAt, values x hx]

/-- In addition to matching both observed operand lists, the result is
    exactly the pointwise logical operation in ascending local PID order. -/
theorem Accounted.fp_field (h : Accounted plan inputs actual)
    {dest left right : Nat} {ty : ScalarType} {op : FieldOp}
    (hs : Step.fpField dest left right ty op ∈ plan.steps) (r : Fin n) :
    entries (actual r) "published" dest = (fiber plan r).map fun pid =>
      (pid, op.eval ty (valueAt inputs left pid) (valueAt inputs right pid)) := by
  have check : fpMapped plan inputs actual dest left right ty op := h.steps _ hs
  obtain ⟨a, b, av, bv, result, _⟩ := check.2.2.2.2 r (List.mem_finRange r)
  rw [result, field_eq_map a (fun x hx => (av x hx).1), field_eq_map b (fun x hx => (bv x hx).1),
      List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]

/-- Each logical PID contributes exactly once, independent of the physical
    ordering of the streams or how many ranks have empty fibers. -/
theorem Accounted.fp_once (h : Accounted plan inputs actual)
    {dest src : Nat} {ty : ScalarType} (hs : Step.fpReduce dest src ty ∈ plan.steps)
    (x : S.Node) :
    ((fpContributors actual dest).map Prod.fst).count (plan.transport.index x) = 1 := by
  have check : fpReduced plan inputs actual dest src ty := h.steps _ hs
  have terms : (fpContributors actual dest).map Prod.fst =
      (List.finRange n).flatMap (fiber plan) := by
    rw [fpContributors, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r hr
    obtain ⟨obs, pids, _⟩ := check.2.2.2.1 r hr
    rw [obs, List.map_map, List.map_map]
    exact pids
  rw [terms, (fiber_partition plan).count_eq, ids_count plan x]

/-- Evidence about actual records. Both the arithmetic sequence and the
    final result are indexed by the observed field in logical PID order.
    No associativity or commutativity assumption enters this statement. -/
structure FPReduction (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (dest src : Nat) (ty : ScalarType) : Prop where
  types : ty ≠ .i64 ∧ plan.ty src = ty ∧ plan.ty dest = ty
  sources : ∀ r, fpTerms (actual r) dest = (entries (actual r) "published" src).map (src, ·) ∧
    entries (actual r) "published" src = (fiber plan r).map fun pid =>
      (pid, valueAt inputs src pid)
  once : ∀ x, ((fpContributors actual dest).map Prod.fst).count (plan.transport.index x) = 1
  ordered : fpObserved actual src =
    ((List.range (ids plan).length).map (valueAt inputs src)).toArray
  owners : ∀ x, (plan.owner (plan.transport.index x)).val = plan.transport.rank x
  additions : ∀ r, fpAdds (actual r) dest =
    (fpTree (FPOp.eval .add ty) (fpObserved actual src)).filter
      (fun e => plan.owner e.left == r)
  receipts : ∀ r, fpReceipts (actual r) dest ty =
    (fpAdds (actual r) dest).filterMap (fpOperand plan r)
  root : ∃ (x : S.Node) (bits : UInt64), plan.transport.index x = 0 ∧
    Butterfly.reduce (FPOp.eval .add ty) (fpObserved actual src) = some bits ∧
    located actual "root" dest = [(plan.transport.rank x, 0, bits)] ∧
    inputs.lookup dest 0 = some bits ∧ ty.valid bits

/-- Maximum replay checks the selected logical tree, including the bits
    published by the owner of PID zero. -/
theorem Accounted.maximum (h : Accounted plan inputs actual)
    {dest src : Nat} {ty : ScalarType} (hs : Step.reduceMax dest src ty ∈ plan.steps) :
    Butterfly.reduce (maxWord ty) (fpObserved actual src) = some (valueAt inputs dest 0) ∧
    inputs.lookup dest 0 = some (valueAt inputs dest 0) := by
  have check : fpReduced plan inputs actual dest src ty true := h.steps _ hs
  obtain ⟨_, _, _, _, _, _, _, tree, _, reference, _⟩ := check
  exact ⟨tree, reference⟩

theorem Accounted.fp_reduction (h : Accounted plan inputs actual)
    {dest src : Nat} {ty : ScalarType} (hs : Step.fpReduce dest src ty ∈ plan.steps) :
    FPReduction plan inputs actual dest src ty := by
  have check : fpReduced plan inputs actual dest src ty := h.steps _ hs
  obtain ⟨fp, srcTy, destTy, ranks, owners, keys, found, tree, published, reference⟩ := check
  refine ⟨⟨fp, srcTy, destTy⟩, ?_, h.fp_once hs, ?_,
    fun x => eq_of_beq (List.all_eq_true.mp owners x (S.nodes.complete x)), ?_, ?_, ?_⟩
  · intro r
    obtain ⟨obs, pids, values, _⟩ := ranks r (List.mem_finRange r)
    exact ⟨obs, field_eq_map pids fun x hx => (values x hx).1⟩
  · have values : ∀ x ∈ fpByPID actual src, inputs.lookup src x.1 = some x.2 := by
      intro x hx
      unfold fpByPID at hx
      obtain ⟨r, hr, member⟩ := List.mem_flatMap.mp ((List.mergeSort_perm _ _).mem_iff.mp hx)
      exact ((ranks r hr).2.2.1 x member).1
    rw [fpObserved, field_eq_map keys values, List.map_map]
    rfl
  · intro r
    exact (ranks r (List.mem_finRange r)).2.2.2.1
  · intro r
    exact (ranks r (List.mem_finRange r)).2.2.2.2
  · cases hr : (S.nodes.list ()).find? (fun x => plan.transport.index x == 0) with
    | none => simp [hr] at found
    | some x =>
      have zero := List.find?_some hr
      refine ⟨x, valueAt inputs dest 0, eq_of_beq zero, tree, ?_, reference⟩
      simpa only [hr, Option.toList_some, List.map_cons, List.map_nil] using published

/-- Every remote right operand is witnessed by the matching send, post
    and completed receive at the two physical owners, with the same bits. -/
theorem FPReduction.packet {dest src : Nat} {ty : ScalarType}
    (evidence : FPReduction plan inputs actual dest src ty) (links : Aligned plan actual)
    {r : Fin n} {e : FPAddition} (mem : e ∈ fpAdds (actual r) dest)
    (remote : plan.owner e.right ≠ r) :
    ∃ step, let peer := plan.owner e.right
            let p : PairPacket := ⟨⟨step, dest, e.stride, e.left, e.right, 4, 1, ty⟩, e.y⟩
            p ∈ pairSent (actual peer) r.val ∧
            p.header ∈ pairPosted (actual r) peer.val ∧
            p ∈ pairCompleted (actual r) peer.val := by
  let peer := plan.owner e.right
  have seen : FPTransfer.mk peer.val e.stride e.left e.right e.y ∈ fpReceipts (actual r) dest ty := by
    rw [evidence.receipts]
    exact List.mem_filterMap.mpr ⟨e, mem, by simp [fpOperand, remote, peer]⟩
  obtain ⟨⟨fromRank, ⟨⟨step, site, stride, left, right, tag, count, code⟩, bits⟩⟩, obs, eq⟩ :=
    List.mem_filterMap.mp seen
  change (if site = dest ∧ tag = 4 ∧ count = 1 ∧ code = ty
    then some (FPTransfer.mk fromRank stride left right bits) else none) = some _ at eq
  split at eq <;> try contradiction
  rename_i header
  obtain ⟨siteEq, tagEq, countEq, codeEq⟩ := header
  simp only [Option.some.injEq, FPTransfer.mk.injEq] at eq
  obtain ⟨senderEq, strideEq, leftEq, rightEq, bitsEq⟩ := eq
  subst site tag count code fromRank stride left right bits
  refine ⟨step, ?_⟩
  simp only [links.fpDelivery, ← links.fpStatuses]
  have recv : PairPacket.mk ⟨step, dest, e.stride, e.left, e.right, 4, 1, ty⟩ e.y ∈
      pairCompleted (actual r) (plan.owner e.right).val :=
    List.mem_filterMap.mpr ⟨_, obs, by simp [peer]⟩
  exact ⟨recv, List.mem_map_of_mem recv, recv⟩

/-- For every observed addition, any distributed execution on this
    placement and these leaves has precisely the recorded operand bits
    on their owners, the right-hand payload on a remote edge, and the
    recorded result on the left owner at the next stage. -/
theorem FPReduction.execution {dest src : Nat} {ty : ScalarType}
    (evidence : FPReduction plan inputs actual dest src ty)
    {state : Nat → Butterfly.State (Fin n) UInt64}
    {received : Nat → Butterfly.Receipts (Fin n) UInt64}
    (run : Butterfly.Execution (FPOp.eval .add ty) (fpObserved actual src) plan.owner state received)
    {r : Fin n} {e : FPAddition} (mem : e ∈ fpAdds (actual r) dest) :
    ∃ k, k < Butterfly.height (fpObserved actual src).size ∧ e.stride = 2^k ∧
      plan.owner e.left = r ∧ state k r e.left = some e.x ∧
      state k (plan.owner e.right) e.right = some e.y ∧
      (r ≠ plan.owner e.right → received k (plan.owner e.right) r e.right = some e.y) ∧
      e.result = FPOp.eval .add ty e.x e.y ∧ state (k+1) r e.left = some e.result := by
  rw [evidence.additions] at mem
  obtain ⟨member, rank⟩ := List.mem_filter.mp mem
  obtain ⟨k, i, hk, stride, left, right, hx, hy, result, _⟩ := fpTree_step member
  have owner : plan.owner e.left = r := eq_of_beq rank
  have pair := run.pair k i hk hx hy
  rw [← left, ← right, owner, ← result] at pair
  exact ⟨k, hk, stride, owner, pair.1, pair.2.1, pair.2.2.1, result, pair.2.2.2⟩

end LLVOS.Protocol.Native
