module

import FinSystemProofs
import CoTangent
import LLVOS.SSA.Sound
import LLVOS.LLO1.Sound
import LLVOS.LLO1.Transfer

#print axioms FinSystem.Hom.assoc
#print axioms FinSystem.emptyIsInitial
#print axioms FinSystem.pointIsTerminal
#print axioms FinSystem.sumIsCoproduct
#print axioms FinSystem.pathFunctorEquiv
#print axioms FinSystem.discreteAdjunction
#print axioms FinSystem.Placement.roundRobin
#print axioms FinSystem.Placement.buckets_eq
#print axioms FinSystem.Placement.comp
#print axioms CoTangent.Borrow.compatible_iff
#print axioms CoTangent.copy_transpose
#print axioms CoTangent.regroup
#print axioms FinSystem.Placement.partition
#print axioms FinSystem.neighbor_inverse
#print axioms FinSystem.Exchange.unique_source
#print axioms FinSystem.Port.nodup_sources
#print axioms FinSystem.Port.sources
#print axioms FinSystem.Port.filled
#print axioms FinSystem.Port.peer_perm
#print axioms FinSystem.Port.peer_fifo
#print axioms FinSystem.Exchange.peer_perm
#print axioms FinSystem.Exchange.peer_fifo
#print axioms FinSystem.Placement.users_partition
#print axioms FinSystem.Enumeration.count_partition
#print axioms LLVOS.SSA.indexed
#print axioms LLVOS.SSA.successor
#print axioms LLVOS.SSA.predecessor
#print axioms LLVOS.SSA.phi_input
#print axioms LLVOS.LLO1.snapshot_iff
#print axioms LLVOS.LLO1.index_reads_iff
#print axioms LLVOS.LLO1.Partition.cut_mono
#print axioms LLVOS.LLO1.Partition.cut_end
#print axioms LLVOS.LLO1.Partition.owner_bounds
#print axioms LLVOS.LLO1.Partition.owner_unique
#print axioms LLVOS.LLO1.Partition.snapshot_source
#print axioms LLVOS.LLO1.Partition.local_offset
#print axioms LLVOS.LLO1.Linear.exclusive
#print axioms LLVOS.LLO1.Linear.sameReduction
#print axioms LLVOS.LLO1.Linear.wait_consumes
#print axioms LLVOS.LLO1.Linear.no_double_wait
#print axioms LLVOS.LLO1.Linear.returned
#print axioms LLVOS.LLO1.Ref.split_partition
#print axioms LLVOS.LLO1.Ref.staged_private
#print axioms LLVOS.LLO1.Ref.retire_pending
#print axioms LLVOS.LLO1.Ref.retire_last
#print axioms LLVOS.LLO1.Ref.failed_wait
#print axioms LLVOS.LLO1.divide_zero
#print axioms LLVOS.LLO1.signed_overflow
#print axioms LLVOS.LLO1.Ref.stage_next
#print axioms LLVOS.LLO1.Ref.zero_budget
