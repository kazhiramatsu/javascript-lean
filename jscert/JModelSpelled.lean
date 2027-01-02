import JModelPipeline

/-!
Bind a candidate to the complete rendering of the program. A different
spelling or an invalid header cannot satisfy the source check.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

/-- For a spelling-based profile, a candidate can only decode an identical body. -/
def spelled {A : Type} (render : A → String) (p : A) (body : String) : Option A :=
  if body = render p then some p else none

theorem spelling_iff {A : Type} {render : A → String} {p : A} {fact : A → Prop} :
    Accepted sys s (fun text => .ok text) (spelled render p) mode src fact ↔
      (∃ h, headerOK h = true ∧ src = script mode (h ++ render p)) ∧ fact p := by
  rw [accepted_iff]
  constructor
  · rintro ⟨body,q,⟨h,b,bound,trivia,read⟩,parsed,ok⟩
    cases read
    rw [spelled] at parsed
    split at parsed
    · next same =>
      cases parsed
      rw [same] at bound
      exact ⟨⟨h,trivia,bound⟩,ok⟩
    · cases parsed
  · rintro ⟨⟨h,trivia,bound⟩,ok⟩
    exact ⟨render p,p,⟨h,_,bound,trivia,rfl⟩,by rw [spelled,ite_eq_left rfl],ok⟩

end JsProof.JSCert.Registered.Files
