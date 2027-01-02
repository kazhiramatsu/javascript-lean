import JModelJSONStringifyFile
import Test262JSONStringNumber

/-!
Render each finite binary result with the required decimal round trip.
Assertion and diagnostic templates keep their length checks. Each
assertion begins with the original one-binding frame for its row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONNumberFile
open Test262 JSONStringNumber
open Values (Text)
open IsolatedRead (demand)
open AsyncMachine (Ends)

def CompareAt (state : JSONStringRealm.State) (s : Text) (q : Assertion) :=
  (fill s q.expectation).length ≤ 9007199254740991 ∧
  (fill s q.diagnostic).length ≤ 9007199254740991 ∧
  ∃ h, JSONEffect.Emit (JSONStringifyFile.call {value := q.term}) state (.normal (want s q),h)

theorem compare_at {state s q} : CompareAt state s q ↔ Compares state s q :=
  and_congr .rfl (and_congr .rfl (exists_congr fun _ => JSONStringifyFile.called))

def RowRun (body : JSONStringNumber.Loop) (r : Row) :=
  ∃ n, JSONDecimal.Computes r.input n ∧ n.isFinite = true ∧
    Ends (demand (NumberText.render n)) () r.expected () ∧
    ∀ q ∈ body.assertions, CompareAt (frame body.value n) r.expected q

theorem row {body r} : RowRun body r ↔ Passes body r := by
  refine exists_congr fun _ => and_congr .rfl (and_congr .rfl ?_)
  rw [IsolatedRead.trace,IsolatedRead.asked,NumberText.render_iff,and_assoc]
  exact and_congr .rfl (and_congr .rfl
    (forall_congr' fun _ => forall_congr' fun _ => compare_at))

def Evidence (p : JSONStringNumber.Program) := ∀ r ∈ p.rows, RowRun p.loop r

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  forall_congr' fun _ => forall_congr' fun _ => row

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONStringNumber.Pass strict src ↔ Accepted sys s JSONStringNumber.lexAll JSONStringNumber.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONNumberFile
