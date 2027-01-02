import FlowClassicForUpdateOps
import FlowLinearObserve
import Test262ClassicForUpdateSeries

/-!
Test every recorded operation. Multiplication and scaling must stay
representable, subtraction may not underflow, and halving must have
an integral result. Earlier events remain visible to the next job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForUpdateComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicForComposition (Actions Models Execution execution_iff within within_iff)
open ClassicForUpdate (Event Head Test Body Update Cycle Op Relation)
open ForOf (Exit Scalar Fault)
open ClassicForUpdate (Exact fits Sound Goal Job normal budget)
variable {s t : Memory} {j : Job} {r : ClassicFor.Final Memory}


def history : List Event → List (Memory → Bool)
  | [] => []
  | e::rest => (fun _ => e.allowed) :: history rest

theorem history_eq (es : List Event) (s : Memory) :
    (history es).all (· s) = es.all Event.allowed := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [history,List.all_cons,List.all_cons,ih]

def verify (g : Goal) (out : ClassicForComposition.Answer) : Code Memory Unit :=
  .read fun s => observe [fun _ => normal out.2,fun t => fits t.i,fun t => fits t.j]
    (observe (history s.events) (observe [fun t => g.test t] (.done ())))

theorem verify_iff {g : Goal} :
    Trace (verify g (r.phase,r.exit)) r.state () t ↔ ClassicForUpdate.Agreed g r ∧ r.state = t := by
  rw [Trace,Flow.VM.execution_iff,verify,Flow.Runs.read_iff,observe_iff,
    observe_iff,history_eq,observe_iff,Flow.Runs.done_iff]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    ClassicForUpdate.Agreed,ClassicForUpdate.normal_iff,ClassicForUpdate.goal_iff,
    true_and,and_assoc]

def job (j : Job) : Code Memory Unit :=
  (within (machine j.cycle) [] budget).bind (verify j.goal)

theorem job_iff : Trace (job j) s () t ↔ ClassicForUpdate.Finished j s t := by
  rw [job,bind_iff]
  constructor
  · rintro ⟨⟨phase,exit⟩,u,ran,verified⟩
    let result : ClassicFor.Final Memory := ⟨phase,exit,u⟩
    obtain ⟨n,ok,loop⟩ := (within_iff (r := result)).mp ran
    exact ⟨n,result,ok,(execution_iff (models _)).mp loop,(verify_iff (r := result)).mp verified⟩
  · rintro ⟨n,result,ok,loop,last⟩
    exact ⟨_,_,within_iff.mpr ⟨n,ok,(execution_iff (models _)).mpr loop⟩,
      (verify_iff (r := result)).mpr last⟩

theorem certified (ok : Trace (job j) s () t) :
    Exact t.i ∧ Exact t.j ∧ (∀ e ∈ t.events, Sound e) ∧ j.goal.Holds t :=
  (job_iff.mp ok).exact

end JsProof.Test262.ClassicForUpdateComposition
