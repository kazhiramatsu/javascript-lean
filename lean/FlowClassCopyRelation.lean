import FlowClassCopyMethods

/-! Both property transfer profiles are instances of the same VM.
    A successful prefix and an abrupt operation determine all remaining
    effects, even if the caller supplied additional keys. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PropertyTransfer
open Objects (Heap ObjectId Key Object)
open Objects.Assign (Ops Event Request Trace)
open Linear (Code effect sequence machine runs_iff)
variable {S A B : Type}
open Objects.Assign (copyKey each)
variable {ops : Ops S} {run : Handler S} {h u t : Heap S} {i j : ObjectId}

theorem executed (ok : Handles ops run) {p : Objects.Assign.Plan A} {out} :
    Execution run h p out ↔ p.run ops h = some out :=
  (execution_iff ok).trans Objects.Assign.run_iff.symm

theorem spread_iff (ok : Handles ops run) {v excluded out} :
    Execution (creating run) h (Objects.Copy.program i v excluded) out ↔
      Objects.Copy.Copies ops h i v excluded out :=
  execution_iff (creating_iff ok)

theorem assign_iff (ok : Handles ops run) {target sources out} :
    Execution run h (Objects.Assign.program target sources) out ↔
      Objects.Assign.Assigns ops h target sources out :=
  execution_iff ok

theorem assignment_log (ok : Handles ops run) {target sources out}
    (ran : Execution run h (Objects.Assign.program target sources) out) :
    Objects.Assign.Replay ops h out.events out.heap :=
  ((assign_iff ok).mp ran).replay

theorem spread_log (ok : Handles ops run) {v excluded out}
    (ran : Execution (creating run) h (Objects.Copy.program i v excluded) out) :
    Objects.Assign.Replay (Objects.Copy.operations ops) h out.events out.heap :=
  ((spread_iff ok).mp ran).replay

theorem partial_commit (ok : Handles ops run) {front prior key seen result}
    (before : Execution (creating run) h (each (copyKey i j) front) ⟨.normal (),u,prior⟩)
    (stopped : Execution (creating run) u (copyKey i j key) ⟨result,t,seen⟩)
    (abrupt : result ≠ .normal ()) (tail : List Key) :
    Execution (creating run) h (each (copyKey i j) (front ++ key::tail))
      ⟨result,t,prior ++ seen⟩ :=
  (executed (creating_iff ok)).mpr (Objects.Copy.partial_commit
    ((executed (creating_iff ok)).mp before) ((executed (creating_iff ok)).mp stopped) abrupt)

end JsProof.Flow.PropertyTransfer
