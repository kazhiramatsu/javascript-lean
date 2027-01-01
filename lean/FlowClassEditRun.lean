import FlowClassEditEnds
import FlowClassEditTrace

/-! Reserve the complete action list only after preparation succeeds.
    An exhausted budget cannot turn into a catchable JS exception. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EditSchedule
open Objects
open Objects.ArrayEdit (Action Ops)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

open Objects.ArrayUpdate (Request)

def plan (m : Methods S Q R) (r : Request) : Code S Q R ArrayUpdate.Plan :=
  match r.method with
  | .cut kind =>
    Coercion.transform (cut m ⟨kind,r.receiver,r.args⟩) (Outcome.map ArrayUpdate.Plan.cut)
  | .ends kind =>
    Coercion.transform (ends m kind r.receiver r.args) (Outcome.map ArrayUpdate.Plan.ends)

theorem plan_iff (ok : Models sys m ops) (r) :
    Implements sys (plan m r) (fun h => ArrayUpdate.prepare ops h r) := by
  intro h a t
  dsimp only [plan,ArrayUpdate.prepare]
  cases r.method with
  | cut k =>
    exact ObjectEffect.map (cut_iff ok ⟨k,r.receiver,r.args⟩) (Outcome.map ArrayUpdate.Plan.cut)
  | ends k =>
    exact ObjectEffect.map (ends_iff ok k r.receiver r.args) (Outcome.map ArrayUpdate.Plan.ends)

def invoke (m : Methods S Q R) (r : Request) (budget : Nat) : Code S Q R Objects.Value :=
  next (plan m r) fun p =>
    if p.work ≤ budget then finish m p else .blocked "array edit budget"

theorem invoke_iff (ok : Models sys m ops) (r budget) :
    Implements sys (invoke m r budget) (fun h => ArrayUpdate.invoke ops h r budget) := by
  intro h out t
  refine chain
    (k := fun p => if p.work ≤ budget then finish m p else .blocked "array edit budget")
    (g := fun p u => if p.work ≤ budget then
      (ArrayEdit.perform ops u p.script).map (ArrayUpdate.outcome p) else none)
    (plan_iff ok r) ?_
  intro p u a v
  dsimp only
  by_cases room : p.work ≤ budget
  · rw [ite_eq_left room,ite_eq_left room]
    exact finish_iff ok p
  rw [ite_eq_right room,ite_eq_right room]
  exact Implements.blocked _

theorem invoked {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {r budget h result t} :
    VM.Trace e (VM.start (invoke m r budget) h) (VM.start (.done result) t) ↔
      ∃ n, ArrayUpdate.Executes ops h r (result,t) n ∧ n ≤ budget :=
  (Implements.trace (invoke_iff ok r budget)).trans ArrayUpdate.invoke_iff

theorem refusal (ok : Models sys m ops) {h r p t budget out u}
    (ready : Runs sys (plan m r) h (.normal p) t)
    (short : budget < p.script.length) : ¬ Runs sys (invoke m r budget) h out u :=
  Effect.Implements.missing (invoke_iff ok r budget)
    (ArrayUpdate.refusal ((plan_iff ok r).mp ready) short)

end JsProof.Flow.EditSchedule
