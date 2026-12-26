module

public import LLVOS.RankTrace
public import LLVOS.Protocol

@[expose] public section

/-! A host is an observed OS boot. MPI processor names and OS names must
    induce the same partition. MPI shared-memory domains can refine that
    partition. They cannot identify ranks in distinct kernels. -/

namespace LLVOS.Host

open RankTrace (Trace)
variable {n : Nat}

structure Profile where
  processor : String
  hostname : String
  boot : String
  library : String
  provider : String
  deriving DecidableEq, Repr

def text (name : String) (e : RankTrace.Event) (optional := false) : Except String String := do
  unless e.kind == name && e.step == 0 && e.handle == 0 do throw s!"expected {name} record"
  unless (optional || !e.args.isEmpty) && e.args.all (fun b => 0 < b && b < 256) do
    throw s!"invalid or missing {name} bytes"
  let some value := String.fromUTF8? ⟨e.args.map Nat.toUInt8⟩
    | throw s!"invalid {name} encoding"
  return value

def validBoot (id : String) : Bool :=
  let parts := id.splitOn "-"
  parts.map String.length == [8, 4, 4, 4, 12] &&
    parts.all (fun part => part.toList.all fun x => x.isDigit || ('a' ≤ x && x ≤ 'f')) &&
    id != "00000000-0000-0000-0000-000000000000"

def decode (t : Trace) : Except String Profile := do
  let [a, b, c, d, e] := t.toList | throw "incomplete host profile"
  let processor ← text "processor" a
  let hostname ← text "hostname" b
  let boot := (← text "boot" c).toLower
  unless validBoot boot do throw "invalid kernel boot ID"
  return ⟨processor, hostname, boot, ← text "library" d, ← text "fi-provider" e true⟩

def Agree (a b : Profile) : Prop :=
  (a.processor = b.processor ↔ a.boot = b.boot) ∧
  (a.hostname = b.hostname ↔ a.boot = b.boot)

instance (a b : Profile) : Decidable (Agree a b) := by unfold Agree; infer_instance

def Compatible (domains : Array Nat) (hosts : Fin n → Profile) (a b : Fin n) : Prop :=
  domains.isEmpty = false → domains[a.val]? = domains[b.val]? → (hosts a).boot = (hosts b).boot

instance (domains : Array Nat) (hosts : Fin n → Profile) (a b : Fin n) :
    Decidable (Compatible domains hosts a b) := by unfold Compatible; infer_instance

structure Placement (domains : Array Nat) (observed : Fin n → Trace) where
  hosts : Fin n → Profile
  recorded : ∀ r, (decode (observed r)).toOption = some (hosts r)
  names : ∀ a b, Agree (hosts a) (hosts b)
  localDomains : ∀ a b, Compatible domains hosts a b
  separated : ∃ a b, (hosts a).boot ≠ (hosts b).boot

def certify (shared : Bool) (domains : Array Nat) (observed : Fin n → Trace) :
    Except String (Placement domains observed) := do
  RankTrace.checkDomains shared n domains
  let rs := List.finRange n
  let data ← rs.mapM fun r => (decode (observed r)).mapError fun msg => s!"rank {r.val} {msg}"
  let .isTrue len := decEq data.length n | throw "missing host profiles"
  let hosts := fun r : Fin n => data[r.val]'(by omega)
  let .isTrue recorded := (inferInstance : Decidable (∀ r ∈ rs, (decode (observed r)).toOption = some (hosts r)))
    | throw "host profile changed"
  let .isTrue names := (inferInstance : Decidable (∀ a ∈ rs, ∀ b ∈ rs, Agree (hosts a) (hosts b)))
    | throw "MPI and OS host names disagree with the kernel partition"
  let .isTrue localDomains := (inferInstance : Decidable (∀ a ∈ rs, ∀ b ∈ rs, Compatible domains hosts a b))
    | throw "MPI shared-memory domain spans different hosts"
  let .isTrue separated := (inferInstance : Decidable (∃ a ∈ rs, ∃ b ∈ rs, (hosts a).boot ≠ (hosts b).boot))
    | throw "expected at least two distinct hosts"
  return ⟨hosts, fun r => recorded r (List.mem_finRange r),
    fun a b => names a (List.mem_finRange a) b (List.mem_finRange b),
    fun a b => localDomains a (List.mem_finRange a) b (List.mem_finRange b),
    by obtain ⟨a, _, b, _, ne⟩ := separated; exact ⟨a, b, ne⟩⟩

variable {domains : Array Nat} {observed : Fin n → Trace}

/-- Number the observed boots in order of first rank. This second placement
    can be composed with the application's PID-to-rank placement. -/
def Placement.boots (h : Placement domains observed) :=
  ((List.finRange n).map fun r => (h.hosts r).boot).eraseDups

def Placement.host (h : Placement domains observed) (r : Fin n) : Fin h.boots.length :=
  ⟨h.boots.idxOf (h.hosts r).boot, List.idxOf_lt_length_of_mem (by
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))⟩

def Placement.ranks (h : Placement domains observed) :
    FinSystem.Placement (.flat n) (.flat h.boots.length) :=
  let _ : DecidableEq (FinSystem.flat h.boots.length).Node := inferInstanceAs (DecidableEq (Fin _))
  .ofHom (FinSystem.toFlat (S := .flat n) h.host)

theorem Placement.host_iff (h : Placement domains observed) (a b : Fin n) :
    h.ranks.node a = h.ranks.node b ↔ (h.hosts a).boot = (h.hosts b).boot := by
  change h.host a = h.host b ↔ _
  have get (r) : h.boots[h.host r] = (h.hosts r).boot :=
    List.getElem_idxOf (h.host r).isLt
  constructor
  · intro eq
    exact (get a).symm.trans ((congrArg h.boots.get eq).trans (get b))
  · intro eq
    apply Fin.ext
    exact congrArg (fun id => h.boots.idxOf id) eq

theorem Placement.partition (h : Placement domains observed) {S : FinSystem}
    (d : Protocol.Direct S n) :
    ((List.finRange h.boots.length).flatMap (d.placement.comp h.ranks).fiber).Perm
      (S.nodes.list ()) :=
  (d.placement.comp h.ranks).partition

def Placement.batches (h : Placement domains observed) {α : Type} (f : Fin n → List α) :=
  (List.finRange h.boots.length).map fun b => (h.ranks.fiber b).flatMap f

theorem Placement.regroup (h : Placement domains observed) {α : Type} (f : Fin n → List α) :
    (h.batches f).flatten.Perm ((List.finRange n).flatMap f) := by
  let ranks : Fin h.boots.length → List (Fin n) := h.ranks.fiber
  have hp : ((List.finRange h.boots.length).flatMap ranks).Perm (List.finRange n) :=
    h.ranks.partition
  have regrouped := hp.flatMap_right f
  rw [List.flatMap_assoc] at regrouped
  exact regrouped

/-- Within a host keep the rank component of a physical address. Distinct
    rank arenas can have identical region IDs and local offsets. -/
def Placement.atRank (h : Placement domains observed) {α : Type} (f : Fin n → List α)
    (r : Fin n) (b : Fin h.boots.length) : List α :=
  let rs : List (Fin n) := h.ranks.fiber b
  (rs.filter (· == r)).flatMap f

theorem Placement.atRank_eq (h : Placement domains observed) {α : Type} (f : Fin n → List α)
    (r : Fin n) (b : Fin h.boots.length) :
    h.atRank f r b = if h.host r = b then f r else [] := by
  let rs : List (Fin n) := h.ranks.fiber b
  have nd : rs.Nodup := h.ranks.nodup b
  have mem : r ∈ rs ↔ h.host r = b := h.ranks.mem_fiber r b
  change (rs.filter (· == r)).flatMap f = _
  rw [List.filter_beq, nd.count]
  by_cases here : h.host r = b <;> simp [mem, here]

/-- A relabeling of a single MPI host or a synthetic domain split is
    insufficient to establish a multi-host run. -/
theorem Placement.distinct (h : Placement domains observed) :
    ∃ a b, a ≠ b ∧ (h.hosts a).processor ≠ (h.hosts b).processor ∧
      (h.hosts a).hostname ≠ (h.hosts b).hostname ∧ (h.hosts a).boot ≠ (h.hosts b).boot ∧
      (domains.isEmpty = false → domains[a.val]? ≠ domains[b.val]?) := by
  obtain ⟨a, b, ne⟩ := h.separated
  exact ⟨a, b, fun eq => ne (eq ▸ rfl), fun eq => ne ((h.names a b).1.mp eq),
    fun eq => ne ((h.names a b).2.mp eq), ne, fun known eq => ne (h.localDomains a b known eq)⟩

def Placement.locate (h : Placement domains observed) {S : FinSystem}
    (d : Protocol.Direct S n) (x : S.Node) : String :=
  (h.hosts (d.placement.node x)).boot

theorem Placement.remote (h : Placement domains observed) {S : FinSystem}
    (d : Protocol.Direct S n) (flow : FinSystem.Exchange S) (x : S.Node)
    (ne : h.locate d x ≠ h.locate d (flow.target x)) :
    (d.channel flow x).sendRank = some (d.rank (flow.target x)) ∧
    (d.channel flow (flow.target x)).recvRank = some (d.rank x) := by
  exact d.remote flow x (fun eq => ne (congrArg (fun r => (h.hosts r).boot) eq))

end LLVOS.Host
