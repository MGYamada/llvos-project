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

theorem sources_perm (flow : FinSystem.Exchange S) :
    ((S.nodes.list ()).map flow.source).Perm (S.nodes.list ()) := by
  have nd : ((S.nodes.list ()).map flow.source).Nodup := by
    apply List.pairwise_map.mpr
    exact S.nodes.nodup.imp fun {x y} ne eq =>
      ne ((flow.send_receive x).symm.trans ((congrArg flow.target eq).trans (flow.send_receive y)))
  apply (List.perm_ext_iff_of_nodup nd S.nodes.nodup).mpr
  intro x
  exact ⟨fun _ => S.nodes.complete x, fun _ =>
    List.mem_map.mpr ⟨flow.target x, S.nodes.complete _, flow.receive_send x⟩⟩

/-- Local copies and actual completed remote receives jointly form a
    permutation on logical PIDs at both ends. No payload comparison can
    replace these identity checks when two values happen to be equal. -/
theorem Accounted.exchange_partition (h : Accounted plan inputs actual)
    {ticket src : Nat} {dir : Direction} {flow : FinSystem.Exchange S}
    (hs : Step.exchange ticket src dir flow ∈ plan.steps) :
    ((arrivals actual ticket).map Arrival.source).Perm (ids plan) ∧
    ((arrivals actual ticket).map fun x => x.result.2.1).Perm (ids plan) := by
  have check : delivered plan inputs actual ticket src flow := h.steps _ hs
  constructor
  · refine (check.1.map _).trans ?_
    rw [List.map_map]
    have hp := (sources_perm flow).map plan.transport.index
    rw [List.map_map] at hp
    exact hp
  · refine (check.1.map _).trans ?_
    rw [List.map_map]
    exact .refl _

/-- For every logical destination y, the unique observed delivery is
    precisely from its FinSystem predecessor. Its value is present at
    publication of the input on the sender and of the result on the owner. -/
def ExchangeAt (plan : Plan S n) (inputs : Inputs) (actual : Fin n → Trace)
    (ticket src : Nat) (flow : FinSystem.Exchange S) (y : S.Node) : Prop :=
    let item := routed plan.transport flow inputs src y
    item ∈ arrivals actual ticket ∧
    ((arrivals actual ticket).map Arrival.source).count (plan.transport.index (flow.source y)) = 1 ∧
    ((arrivals actual ticket).map fun x => x.result.2.1).count (plan.transport.index y) = 1 ∧
    (item.origin, item.source, item.result.2.2) ∈ located actual "published" src ∧
    item.result ∈ located actual "published" ticket ∧
    inputs.lookup src item.source = some item.result.2.2 ∧
    inputs.lookup ticket item.result.2.1 = some item.result.2.2

theorem Accounted.exchange (h : Accounted plan inputs actual)
    {ticket src : Nat} {dir : Direction} {flow : FinSystem.Exchange S}
    (hs : Step.exchange ticket src dir flow ∈ plan.steps) (y : S.Node) :
    ExchangeAt plan inputs actual ticket src flow y := by
  have check : delivered plan inputs actual ticket src flow := h.steps _ hs
  have here := check.1.mem_iff.mpr (List.mem_map.mpr ⟨y, S.nodes.complete y, rfl⟩)
  obtain ⟨sources, destinations⟩ := h.exchange_partition hs
  refine ⟨here, ?_, ?_, check.2.2.1.mem_iff.mpr (List.mem_map.mpr ⟨_, here, rfl⟩),
    check.2.1.mem_iff.mpr (List.mem_map.mpr ⟨_, here, rfl⟩), check.2.2.2 _ here⟩
  · rw [sources.count_eq, ids_count plan (flow.source y)]
  · rw [destinations.count_eq, ids_count plan y]

end LLVOS.Protocol.Native
