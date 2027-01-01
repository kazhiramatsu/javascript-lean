import FlowClassRetarget
import FlowClassLinearScope
import FlowClassSeries
import FlowProfileCompose

/-! Run ordinary heap plans alongside callback statements. The same
    heap is shared, and an ordinary plan cannot touch the event log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile.LinearStore
open Linear (effect)
variable {S A : Type} {ops : Objects.ArrayCallback.Ops S} {x : Linear.Code (Store S) A}

def memory : Linear.Cell (State S) (Store S) where
  get := State.heap
  put s u := {s with heap := u}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def wrap (p : Linear.Code (Store S) A) : Code S A :=
  RequestFree.embed (memory.embed p)

theorem framed {h t log seen a} :
    Runs (machine ops) (wrap x) ⟨h,log⟩ a ⟨t,seen⟩ ↔
      effect x h = some (a,t) ∧ log = seen := by
  rw [wrap,RequestFree.runs_iff (src := Linear.machine),Linear.Cell.frame]
  constructor
  · rintro ⟨u,ran,eq⟩
    cases eq
    exact ⟨Linear.runs_iff.mp ran,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,Linear.runs_iff.mpr ok,rfl⟩

theorem performs {cmd : Linear.Code (Store S) Unit} {h out}
    (done : effect cmd h = out.map Linear.Commands.receipt) :
    Performs ops h (wrap cmd) out := by
  intro log t
  constructor
  · rintro ⟨seen,ran⟩
    exact (Linear.Commands.exact_run done).mp (Linear.runs_iff.mpr (framed.mp ran).1)
  · intro ok
    exact ⟨log,framed.mpr ⟨Linear.runs_iff.mp ((Linear.Commands.exact_run done).mpr ok),rfl⟩⟩

end JsProof.Flow.Callback.Profile.LinearStore
