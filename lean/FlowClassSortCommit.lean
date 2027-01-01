import FlowClassSortRun

/-! On success, recover the stable permutation and all reads and
    writes. On a failed write, the rest of the schedule is irrelevant. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SortSchedule
open Objects
open Objects.ArraySort (Ops Request Entry Keyer)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : RangeSchedule.Methods S Q R} {ops : Ops S}

variable {r : Request} {h t : Heap S} {fuel : Nat}

theorem normal (ok : RangeSchedule.Models sys m ops.range) {v}
    (ran : Runs sys (invoke m ops r fuel) h (.normal v) t) :
    ∃ p start middle values result,
      Runs sys (prepare m ops r) h (.normal p) start ∧
      Runs sys (scan m p 0 [] fuel) start (.normal values) middle ∧
      Runs sys (RequestFree.embed (arrange p.key values)) middle result middle ∧
      ArraySort.Ordered p.key values result ∧ result.Perm values ∧
      Runs sys (RangeSchedule.walk m (ArraySort.script p result)) middle (.normal ()) t ∧
      (ArraySort.script p result).length = p.length ∧ p.length ≤ fuel ∧ v = .object p.target := by
  obtain ⟨work,path,room⟩ := ArraySort.invoke_iff.mp ((invoke_iff ok r fuel).mp ran)
  obtain ⟨p,s,u,vs,ys,setup,reads,ordered,perm,writes,count,eq,answer⟩ :=
    ArraySort.normal_result path
  rw [eq] at room
  exact ⟨p,s,u,vs,ys,(prepare_iff ok r).mpr setup,(scan_iff ok p 0 [] fuel).mpr (reads.run room),
    RequestFree.runs_iff.mpr (VM.execution_iff.mp (stable.mpr ⟨ordered,rfl⟩)),ordered,perm,
    (RangeSchedule.steps ok).mpr writes,count,room,answer⟩

theorem interrupted (ok : RangeSchedule.Models sys m ops.range)
    {p start middle values result status}
    (setup : Runs sys (prepare m ops r) h (.normal p) start)
    (reads : Runs sys (scan m p 0 [] fuel) start (.normal values) middle)
    (ordered : Runs sys (RequestFree.embed (arrange p.key values)) middle result middle)
    (write : Runs sys (RangeSchedule.walk m (ArraySort.script p result)) middle status t)
    (bad : status ≠ .normal ()) :
    Runs sys (invoke m ops r fuel) h (status.map fun _ => .object p.target) t ∧
    ∃ before a after u, ArraySort.script p result = before ++ a :: after ∧
      Runs sys (RangeSchedule.walk m before) middle (.normal ()) u ∧
      Runs sys (RangeSchedule.action m a) u status t ∧
      ∀ later, Runs sys (RangeSchedule.walk m (before ++ a :: later)) middle status t := by
  obtain ⟨work,path,room⟩ := ArraySort.scan_iff.mp ((scan_iff ok p 0 [] fuel).mp reads)
  have fixed := (stable.mp (VM.execution_iff.mpr (RequestFree.runs_iff.mp ordered))).1
  obtain ⟨before,a,after,u,eq,early,last⟩ := RangeSchedule.committed ok write bad
  refine ⟨(invoke_iff ok r fuel).mpr (ArraySort.invoke_iff.mpr ⟨work,?_,room⟩),
    before,a,after,u,eq,early,last,RangeSchedule.failure ok early last bad⟩
  exact (ArraySort.failed_write ((prepare_iff ok r).mp setup) path fixed
    ((RangeSchedule.steps ok).mp write) bad).1

end JsProof.Flow.SortSchedule
