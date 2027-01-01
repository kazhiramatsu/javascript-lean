import FlowClassRangePrepare
import FlowClassRangeWalk

/-! A range method only starts a bounded traversal after preparation.
    Budget exhaustion has no terminating run, unlike JS exceptions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RangeSchedule
open Objects
open Objects.ArrayRange (Action Request Ops Offset)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def invoke (m : Methods S Q R) (r : Request) (budget : Nat) : Code S Q R Objects.Value :=
  next (prepare m r) fun p =>
    if p.work ≤ budget then
      Coercion.transform (walk m p.script) (Outcome.map fun _ => p.answer)
    else .blocked "array range budget"

theorem invoke_iff (ok : Models sys m ops) (r budget) :
    Implements sys (invoke m r budget) (fun h => ArrayRange.invoke ops h r budget) := by
  intro h a t
  refine chain
    (k := fun p => if p.work ≤ budget then
      Coercion.transform (walk m p.script) (Outcome.map fun _ => p.answer)
      else .blocked "array range budget")
    (g := fun p u => if p.work ≤ budget then
      (ArrayRange.perform ops u p.script).map (Outcome.map fun _ => p.answer)
      else none)
    (prepare_iff ok r) ?_
  intro p s result u
  dsimp only
  by_cases room : p.work ≤ budget
  · rw [ite_eq_left room,ite_eq_left room]
    exact ObjectEffect.map (walk_iff ok p.script) (Outcome.map fun _ => p.answer)
  rw [ite_eq_right room,ite_eq_right room]
  exact Implements.blocked _

theorem invoked {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {r budget h result t} :
    VM.Trace e (VM.start (invoke m r budget) h) (VM.start (.done result) t) ↔
      ∃ n, ArrayRange.Executes ops h r (result,t) n ∧ n ≤ budget :=
  (Implements.trace (invoke_iff ok r budget)).trans ArrayRange.invoke_iff

theorem refusal (ok : Models sys m ops) {h r p t budget out u}
    (ready : Runs sys (prepare m r) h (.normal p) t)
    (short : budget < p.script.length) : ¬ Runs sys (invoke m r budget) h out u :=
  Effect.Implements.missing (invoke_iff ok r budget)
    (ArrayRange.refusal ((prepare_iff ok r).mp ready) short)

end JsProof.Flow.RangeSchedule
