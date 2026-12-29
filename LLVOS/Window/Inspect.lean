module

public import LLVOS.Storage
public import LLVOS.Window.Projection

public section

namespace LLVOS.Window
open Lean

variable {S : FinSystem} {n : Nat} {d : Protocol.Direct S n}

private def routeName : Memory.Backend → String
  | .localView => "local"
  | .importedMapping => "shared"
  | .mpiWindow => "rma"
  | .messages => "messages"
  | .stagedMessages => "staged"

private def describe (r : Fin n) (b : Batch d) : Json :=
  let mode := match b.window.right with
    | .read => "read" | .write => "write" | .accumulate _ => "add"
  Json.mkObj [
    ("handle", toJson b.id), ("mode", toJson mode), ("region", toJson b.window.view.region),
    ("first", toJson b.window.view.first), ("count", toJson b.window.view.count),
    ("group", toJson b.window.right.group?), ("opened", toJson b.opened),
    ("sites", toJson b.sites), ("closed", toJson b.closed), ("commit", toJson b.commit),
    ("participants", toJson (b.plan.ranks.map Fin.val)),
    ("localPids", toJson (b.window.user.localPids d r))]

private def describeMove (x : Transfer n) : Json :=
  Json.mkObj [
    ("step", toJson x.step), ("handle", toJson x.handle),
    ("source", toJson x.source.val), ("target", toJson x.target.val),
    ("owner", toJson x.owner.val), ("ownerPid", toJson x.ownerPid),
    ("offset", toJson x.offset), ("count", toJson x.count),
    ("route", toJson (routeName x.route))]

def Schedule.describeRank {ops} (schedule : Schedule d ops) (r : Fin n) : List (String × Json) :=
  let localPlan := schedule.project r
  let batches := schedule.batches.mergeSort (·.opened ≤ ·.opened)
  [("windows", toJson (batches.map (describe r))),
   ("controls", toJson localPlan.controls),
   ("transfers", toJson (localPlan.transfers.map describeMove))]

/-- Expand only for offline inspection. As with --emit-llvm, an omitted
    domain map models a single shared-memory domain. -/
def inspect (p : CheckedProgram) (n rank : Nat) (domains : Array Nat := #[]) :
    Except String String := do
  let plan ← Protocol.bind p n
  if h : rank < n then
    let r : Fin n := ⟨rank, h⟩
    let (_, schedule) ← Storage.commands p plan.transport domains
    return (Json.mkObj ([
      ("size", toJson n), ("rank", toJson rank), ("nodes", toJson (p.program.layout.size n))] ++
        schedule.describeRank r)).pretty 100
  else throw s!"rank {rank} outside MPI world of size {n}"

end LLVOS.Window
