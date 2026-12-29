import Test262AsyncAtomicAgentRead

/-!
Compare each actual delivered report with its assertion. Record the reaction state and memory in a single observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

open AtomicAgent (initial sent timeline Together)

/-- Both awaits have already produced the values expected by the
assertions. An incorrect count at the final notification then travels
through the rejection arm instead of the fulfilment arm. -/
def postcheck (expected observed : Nat) : Outcome :=
  if expected = observed then unit else .rejected (.testError 0)

theorem last_error (mismatch : n ≠ actual) (v : View) (x y : Text) (a b : Bool) :
    ∃ out, Completed v x y a b (postcheck n actual) out ∧
      out.calls = [.rejected (.testError 0)] ∧ out.ledger.queue = [] ∧
      out.ledger.unhandled = [] := by
  rw [postcheck,ite_eq_right mismatch]
  exact completed _ _ _ _ _ _ rfl

structure Observed (p : Program) (summary : Summary) (little : Bool)
    (trace : List Event) (last : Mail) (out : Result) : Prop where
  reports : sent trace = p.checks ∧ last.received = p.checks
  truthy : ∀ x ∈ last.received, (Datum.text x).truth = true
  running : (p.view.word 1).value = .primitive (amount p.view)
  memory : ∃ t, Together p.view.format (p.view.data little) (p.view.counter little)
      (timeline p.view summary.accesses (extra trace)) zeros t ∧
    (p.view.data little).read t =
      (p.view.data little).read (AtomicCell.commit (p.view.data little) summary.accesses zeros) ∧
    (p.view.counter little).read t = 1
  steps : ∃ x y a b, last.received = [x,y] ∧ availability true trace = [a,b] ∧
      Completed p.view x y a b (postcheck p.post.expected 0) out
  completedOnce : out.calls = [unit]
  fulfilled : out.ledger.lookup 2 = some (.settled unit)
  empty : out.ledger.queue = [] ∧ out.ledger.unhandled = []

theorem Runs.observed (ok : Runs strict p summary) (little : Bool)
    (walk : Steps (initial summary.messages) trace last) (done : Finished last) :
    ∃ out, Observed p summary little trace last out := by
  obtain ⟨a,b,arrivals⟩ := ok.delivery walk done
  have got := AtomicAgent.received_all walk done
  have same := got.trans ok.same
  have sentAll := (AtomicAgent.published walk done).trans ok.same
  have observed := shared ok.executed little walk done (representative ok.executed walk done)
  obtain ⟨out,path,once,idle,clean⟩ := completed p.view p.first p.second a b unit rfl
  refine ⟨out,⟨sentAll,same⟩,?_,count_value _,observed,⟨_,_,a,b,same,arrivals,?_⟩,once,
    path.once.2.2.1,idle,clean⟩
  · rw [got]
    exact ok.truthy
  · rw [postcheck,ite_eq_left (ok.notify p.post rfl)]
    exact path

end JsProof.Test262.AsyncAtomicAgent
