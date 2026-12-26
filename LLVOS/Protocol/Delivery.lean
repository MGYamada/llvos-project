module

public import LLVOS.Protocol.Fields

@[expose] public section

namespace LLVOS.Protocol.Native

variable {S : FinSystem} {n : Nat}
variable {plan : Plan S n} {inputs : Inputs} {actual : Fin n → Trace}

theorem ids_nodup (plan : Plan S n) : (ids plan).Nodup :=
  plan.partition.nodup_iff.mp plan.unique_pids

theorem ids_count (plan : Plan S n) (x : S.Node) :
    (ids plan).count (plan.transport.index x) = 1 := by
  rw [(ids_nodup plan).count, ite_eq_left]
  exact List.mem_map.mpr ⟨x, S.nodes.complete x, rfl⟩

theorem fiber_partition (plan : Plan S n) :
    ((List.finRange n).flatMap (fiber plan)).Perm (ids plan) := by
  refine List.Perm.trans ?_ plan.partition
  induction List.finRange n with
  | nil => exact .nil
  | cons r rs ih => exact (List.mergeSort_perm _ _).append ih

theorem Accounted.members (h : Accounted plan inputs actual)
    {ticket : Nat} {members : Target} {dest : Option Nat}
    (hs : Step.world (.join ticket members dest) ∈ plan.steps) :
    ((located actual "published" ticket).map fun x => x.2.1).Perm
      ((ids plan).filter members.includes) := by
  have nodes := (fiber_partition plan).filter members.includes
  rw [List.filter_flatMap] at nodes
  refine List.Perm.trans ?_ nodes
  apply List.Perm.of_eq
  rw [located, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r hr
  have check : joined plan inputs actual ticket members := h.steps _ hs
  rw [List.map_map]
  exact (check r hr).1

/-- Each rank, including a rank with an empty fiber, participates with
    exactly its published count. The returned count equals the number of
    actual publications over all ranks. -/
theorem Accounted.join (h : Accounted plan inputs actual)
    {ticket : Nat} {members : Target} {dest : Option Nat}
    (hs : Step.world (.join ticket members dest) ∈ plan.steps) (r : Fin n) :
    joins (actual r) ticket =
      [((entries (actual r) "published" ticket).length, (located actual "published" ticket).length)] := by
  have check : joined plan inputs actual ticket members := h.steps _ hs
  have len := (h.members hs).length_eq
  rw [List.length_map] at len
  rw [len]
  exact (check r (List.mem_finRange r)).2.2

/-- Sum the actual local amounts passed to MPI_Allreduce, including
    each empty participant's zero. Every rank observes this sum. -/
theorem Accounted.join_sum (h : Accounted plan inputs actual)
    {ticket : Nat} {members : Target} {dest : Option Nat}
    (hs : Step.world (.join ticket members dest) ∈ plan.steps) (r : Fin n) :
    joins (actual r) ticket =
      [((entries (actual r) "published" ticket).length, (joinCounts actual ticket).sum)] := by
  have total : (joinCounts actual ticket).sum = (located actual "published" ticket).length := by
    unfold joinCounts located
    induction List.finRange n with
    | nil => rfl
    | cons a rs ih =>
      simp only [List.flatMap_cons, h.join hs a, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.sum_cons, List.length_append, List.length_map, ih]
  rw [total, h.join hs]

def activeIds (plan : Plan S n) (flow : FinSystem.Port S) :=
  ((S.nodes.list ()).filter fun x => (flow.target x).isSome).map plan.transport.index

theorem sources_perm (plan : Plan S n) (flow : FinSystem.Port S) (inputs : Inputs) (src : Nat) :
    (((S.nodes.list ()).map (routed plan.transport flow inputs src)).filterMap Arrival.source).Perm
      (activeIds plan flow) := by
  rw [List.filterMap_map]
  have h := flow.sources.map plan.transport.index
  rw [List.map_filterMap] at h
  have eq : Arrival.source ∘ routed plan.transport flow inputs src =
      fun x => (flow.source x).map plan.transport.index := by
    funext y
    cases hy : flow.source y <;> simp [Function.comp, Arrival.source, routed, hy]
  rw [eq]
  exact h

/-- Every destination is published once. Only actual senders appear
    among the origins of received packets and local copies. -/
theorem Accounted.exchange_partition (h : Accounted plan inputs actual)
    {ticket src : Nat} {dir : Direction} {flow : FinSystem.Port S}
    (hs : Step.exchange ticket src dir flow ∈ plan.steps) :
    ((arrivals actual ticket).filterMap Arrival.source).Perm (activeIds plan flow) ∧
    ((arrivals actual ticket).map fun x => x.result.2.1).Perm (ids plan) := by
  have check : delivered plan inputs actual ticket src flow := h.steps _ hs
  constructor
  · exact (check.1.filterMap _).trans (sources_perm plan flow inputs src)
  · refine (check.1.map _).trans ?_
    rw [List.map_map]
    exact .refl _

theorem active_count (plan : Plan S n) (flow : FinSystem.Port S) (x : S.Node) :
    (activeIds plan flow).count (plan.transport.index x) =
      if (flow.target x).isSome then 1 else 0 := by
  have nd : (activeIds plan flow).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.Pairwise.filter _ S.nodes.nodup).imp fun ne h => ne (plan.transport.injective h)
  have member : plan.transport.index x ∈ activeIds plan flow ↔ (flow.target x).isSome := by
    simp only [activeIds, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, eq⟩
      exact plan.transport.injective eq ▸ hy
    · intro h
      exact ⟨x, ⟨S.nodes.complete x, h⟩, rfl⟩
  rw [nd.count]
  simp only [member]

/-- The observed value comes from the unique predecessor or a zero
    boundary. A boundary has no sender and issues no physical receive. -/
def ExchangeAt (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (ticket src : Nat) (flow : FinSystem.Port S) (y : S.Node) : Prop :=
    let d := plan.transport
    let item := routed d flow inputs src y
    item ∈ arrivals actual ticket ∧
    ((arrivals actual ticket).map fun x => x.result.2.1).count (d.index y) = 1 ∧
    item.result ∈ located actual "published" ticket ∧
    inputs.lookup ticket item.result.2.1 = some item.result.2.2 ∧
    match flow.source y with
    | none => item.sender = none ∧ item.result.2.2 = 0 ∧ (d.channel flow y).recvRank = none
    | some x =>
      ((arrivals actual ticket).filterMap Arrival.source).count (d.index x) = 1 ∧
      (d.rank x, d.index x, item.result.2.2) ∈ located actual "published" src ∧
      inputs.lookup src (d.index x) = some item.result.2.2

theorem Accounted.exchange (h : Accounted plan inputs actual)
    {ticket src : Nat} {dir : Direction} {flow : FinSystem.Port S}
    (hs : Step.exchange ticket src dir flow ∈ plan.steps) (y : S.Node) :
    ExchangeAt plan inputs actual ticket src flow y := by
  have check : delivered plan inputs actual ticket src flow := h.steps _ hs
  have here := check.1.mem_iff.mpr (List.mem_map.mpr ⟨y, S.nodes.complete y, rfl⟩)
  obtain ⟨sources, destinations⟩ := h.exchange_partition hs
  refine ⟨here, ?_, check.2.1.mem_iff.mpr (List.mem_map.mpr ⟨_, here, rfl⟩),
    (check.2.2.2 _ here).1, ?_⟩
  · rw [destinations.count_eq, ids_count plan y]
  · cases source : flow.source y with
    | none => simp [routed, source, (plan.transport.boundary flow y source).2]
    | some x =>
      refine ⟨?_, ?_, ?_⟩
      · rw [sources.count_eq, active_count, (flow.matched x y).mpr source]
        rfl
      · apply check.2.2.1.mem_iff.mpr
        exact List.mem_map.mpr ⟨x, S.nodes.complete x, by simp [routed, source]⟩
      · exact (check.2.2.2 _ here).2 (plan.transport.rank x, plan.transport.index x)
          (by simp [routed, source])

end LLVOS.Protocol.Native
