import ValueFileClassification

/- The kernel checks the actual module and contract texts. The first
   module includes all string inputs. In the second, the same body has
   both an isolated mismatch and an input needing prototype lookup. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

namespace JsProof.Values.FileClassificationTests

def identity : Function :=
  {name := "f", param := "x", offset := 0, exported := true, body := .leaf .input,
   domain := {base := .string}, pre := .const true, post := .arg}

def first : Function := {identity with body := .leaf (.unit false 0), post := .lit (.flag false)}

private def okSource := "export function f(x){return x;}"
private def badSource := "export function f(x){return x[0];}"

private def okSpec :=
  r#"{"schema":"js-lean.values/1","module":"a.mjs","mode":"strict-module","functions":[{"name":"f","args":{"x":"string"},"pre":true,"post":{"return":"$x"}}]}"#
private def badSpec :=
  r#"{"schema":"js-lean.values/1","module":"a.mjs","mode":"strict-module","functions":[{"name":"f","args":{"x":"string"},"pre":true,"post":{"return":false}}]}"#

theorem identity_bound : Bound "a.mjs" okSource okSpec [identity] := binding rfl

theorem identity_verified : Verified "a.mjs" okSource okSpec := by
  have h := source_claims identity_bound rfl
  exact (h.all_proved_iff (by decide +kernel)).mp rfl

theorem first_bound : Bound "a.mjs" badSource badSpec [first] := binding rfl

theorem first_counterexample :
    FileHas "a.mjs" badSource badSpec (fun f => ∃ x, Counterexample f x) := by
  refine ⟨[first],first_bound,first,.head _,.text [65],?_,exec_iff.mpr rfl,rfl,?_⟩
  · exact (admits_check _ _).mp (by decide +kernel)
  · decide +kernel

theorem first_blocked :
    [ticket first].any Ticket.blocked = true ∧ [ticket first].any Ticket.refuted = false ∧
    ¬ Verified "a.mjs" badSource badSpec := by
  have h := source_claims first_bound rfl
  exact ⟨rfl,rfl,(h.invalid_iff (by decide +kernel)).mpr (.inr (.inl rfl))⟩

-- Without the isolation guard, the proposed equivalence would be false.
theorem purity_needed :
    ¬ ([ticket first].any Ticket.refuted = true ↔
       FileHas "a.mjs" badSource badSpec (fun f => ∃ x, Counterexample f x)) := by
  intro wrong
  have no : [ticket first].any Ticket.refuted = false := first_blocked.2.1
  cases no.symm.trans (wrong.mpr first_counterexample)

-- Answers are per function, so a blocked declaration cannot hide a
-- refutation or an empty domain on a different declaration.
theorem independent_answers :
    let wrong := {identity with name := "g", post := .lit .null}
    let empty := {identity with name := "h", pre := .const false}
    let ts := [first,wrong,empty].map ticket
    ts.any Ticket.blocked = true ∧ ts.any Ticket.refuted = true ∧
      ts.any Ticket.empty = true ∧ ts.all Ticket.proved = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Values.FileClassificationTests

#print axioms JsProof.Values.FileClassificationTests.identity_bound
#print axioms JsProof.Values.FileClassificationTests.identity_verified
#print axioms JsProof.Values.FileClassificationTests.first_bound
#print axioms JsProof.Values.FileClassificationTests.first_counterexample
#print axioms JsProof.Values.FileClassificationTests.first_blocked
#print axioms JsProof.Values.FileClassificationTests.purity_needed
#print axioms JsProof.Values.FileClassificationTests.independent_answers
