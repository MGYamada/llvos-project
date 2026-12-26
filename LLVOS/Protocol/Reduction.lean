module

public import LLVOS.Protocol.Delivery

@[expose] public section

namespace LLVOS.Protocol.Native

variable {S : FinSystem} {n : Nat}
variable {plan : Plan S n} {inputs : Inputs} {actual : Fin n → Trace}

def contributors (actual : Fin n → Trace) (dest : Nat) : List Element :=
  (List.finRange n).flatMap fun r => terms (actual r) dest

/-- The exact PID/value pairs actually folded into the send buffers of
    MPI_Reduce are the corresponding pairs in the input field. -/
theorem Accounted.terms (h : Accounted plan inputs actual)
    {dest src : Nat} {root : S.Node} (hs : Step.world (.sum dest src root) ∈ plan.steps) :
    (contributors actual dest).Perm ((ids plan).map fun pid => (pid, valueAt inputs src pid)) := by
  have check : reduced plan inputs actual dest src root := h.steps _ hs
  refine List.Perm.trans ?_ ((fiber_partition plan).map _)
  apply List.Perm.of_eq
  rw [contributors, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r hr
  obtain ⟨_, pid, values, _⟩ := check.1 r hr
  rw [← pid, List.map_map]
  conv => lhs; rw [← List.map_id (Native.terms (actual r) dest)]
  apply List.map_congr_left
  intro item hi
  simp [valueAt, values item hi]

theorem Accounted.once (h : Accounted plan inputs actual)
    {dest src : Nat} {root : S.Node} (hs : Step.world (.sum dest src root) ∈ plan.steps)
    (x : S.Node) :
    ((contributors actual dest).map Prod.fst).count (plan.transport.index x) = 1 := by
  have perm := (h.terms hs).map Prod.fst
  rw [List.map_map, show Prod.fst ∘ (fun pid => (pid, valueAt inputs src pid)) = id from rfl,
    List.map_id] at perm
  rw [perm.count_eq, ids_count plan x]

theorem Accounted.idle (h : Accounted plan inputs actual)
    {dest src : Nat} {root : S.Node} (hs : Step.world (.sum dest src root) ∈ plan.steps)
    {r : Fin n} (empty : (plan.project r).pids = []) :
    Native.terms (actual r) dest = [] ∧ partials (actual r) dest = [0] := by
  have check : reduced plan inputs actual dest src root := h.steps _ hs
  obtain ⟨_, pid, _, part⟩ := check.1 r (List.mem_finRange r)
  simp [fiber, empty] at pid
  exact ⟨pid, by simp [part, pid]⟩

def logicalSum (plan : Plan S n) (inputs : Inputs) (src : Nat) : UInt64 :=
  CoTangent.pullbackCopy ((ids plan).map (valueAt inputs src))

/-- Regrouping first by physical rank and then by MPI's reduction tree
    preserves the unsigned 64-bit sum. Every rank supplies one partial. -/
theorem Accounted.partials_sum (h : Accounted plan inputs actual)
    {dest src : Nat} {root : S.Node} (hs : Step.world (.sum dest src root) ∈ plan.steps) :
    CoTangent.pullbackCopy (partialValues actual dest) = logicalSum plan inputs src := by
  have check : reduced plan inputs actual dest src root := h.steps _ hs
  let batches := (List.finRange n).map fun r => (Native.terms (actual r) dest).map Prod.snd
  have matchValues : batches.flatten.Perm ((ids plan).map (valueAt inputs src)) := by
    have hp := (h.terms hs).map Prod.snd
    rw [contributors, List.map_flatMap, List.map_map, List.flatMap_def] at hp
    exact hp
  have parts : partialValues actual dest = batches.map CoTangent.pullbackCopy := by
    unfold partialValues batches
    rw [List.map_map]
    induction List.finRange n with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, (check.1 r (List.mem_finRange r)).2.2.2, ih]
      rfl
  rw [parts]
  exact CoTangent.i64_regroup _ _ matchValues

/-- A single result was published on the physical image of the logical
    root, with exactly the value obtained by traversing all logical PIDs. -/
theorem Accounted.reduction (h : Accounted plan inputs actual)
    {dest src : Nat} {root : S.Node} (hs : Step.world (.sum dest src root) ∈ plan.steps) :
    located actual "root" dest = [(plan.transport.rank root, 0, logicalSum plan inputs src)] ∧
    inputs.lookup dest 0 = some (logicalSum plan inputs src) ∧ plan.transport.index root = 0 := by
  have check : reduced plan inputs actual dest src root := h.steps _ hs
  rw [← h.partials_sum hs]
  exact check.2

/-- Only real senders contribute their input. Zero padding preserves one
    reduction term per PID even for shifts on a nonperiodic axis. -/
def exchangeValues (plan : Plan S n) (inputs : Inputs) (src : Nat) (flow : FinSystem.Port S) :=
  (S.nodes.list ()).map fun x =>
    if (flow.target x).isSome then valueAt inputs src (plan.transport.index x) else 0

theorem exchangeValues_full (plan : Plan S n) (inputs : Inputs) (src : Nat) (flow : FinSystem.Port S)
    (full : ∀ x, (flow.target x).isSome) :
    exchangeValues plan inputs src flow = (ids plan).map (valueAt inputs src) := by
  simp [exchangeValues, ids, full, Function.comp]

/-- A reduction following an exchange folds a permutation of the
    contributing source values and the required boundary zeros. -/
theorem Accounted.exchange_terms (h : Accounted plan inputs actual)
    {ticket src dest : Nat} {dir : Direction} {flow : FinSystem.Port S} {root : S.Node}
    (tx : Step.exchange ticket src dir flow ∈ plan.steps)
    (sum : Step.world (.sum dest ticket root) ∈ plan.steps) :
    ((contributors actual dest).map Prod.snd).Perm (exchangeValues plan inputs src flow) := by
  have ex : delivered plan inputs actual ticket src flow := h.steps _ tx
  have red : reduced plan inputs actual dest ticket root := h.steps _ sum
  have values := (ex.2.1.trans (ex.1.map Arrival.result)).map (fun x => x.2.2)
  have sources := flow.filled 0 (fun x => valueAt inputs src (plan.transport.index x))
  rw [List.map_map, List.map_map] at values
  refine List.Perm.trans ?_ (values.trans sources)
  apply List.Perm.of_eq
  rw [contributors, located, List.map_flatMap, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r hr
  rw [(red.1 r hr).1, List.map_map]
  rfl

/-- Reversed waits and idle ranks preserve the sum over active senders. -/
theorem Accounted.exchange_reduce (h : Accounted plan inputs actual)
    {ticket src dest : Nat} {dir : Direction} {flow : FinSystem.Port S} {root : S.Node}
    (tx : Step.exchange ticket src dir flow ∈ plan.steps)
    (sum : Step.world (.sum dest ticket root) ∈ plan.steps) :
    located actual "root" dest =
      [(plan.transport.rank root, 0, CoTangent.pullbackCopy (exchangeValues plan inputs src flow))] := by
  have terms := (h.terms sum).map Prod.snd
  rw [List.map_map] at terms
  have perm : ((ids plan).map (valueAt inputs ticket)).Perm (exchangeValues plan inputs src flow) :=
    terms.symm.trans (h.exchange_terms tx sum)
  have same : logicalSum plan inputs ticket =
      CoTangent.pullbackCopy (exchangeValues plan inputs src flow) := by
    simpa [logicalSum] using CoTangent.i64_regroup [((ids plan).map (valueAt inputs ticket))]
      (exchangeValues plan inputs src flow) (by simpa using perm)
  rw [← same]
  exact (h.reduction sum).1

end LLVOS.Protocol.Native
