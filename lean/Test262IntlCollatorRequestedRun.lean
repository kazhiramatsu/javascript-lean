import Test262IntlCollatorRequestedMatrix
import ObjectIntlCollatorRequestedLoop
import ObjectIntlCollatorRequestedSearch

/-!
All source assertions are active. Constrain the support data only
for values used by the current loop. The built-in sample establishes
that the environmental hypotheses have simultaneous models.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorRequested
open Values Objects


open Intl.CollatorKeys (Data sample)
open Intl.CollatorRequested
open Intl.Preference (Features)

def verify : Bool → Program → Bool
  | false,.omitted xs expected yes => decide (xs = extensions.map Extension.suffix) && expected && yes
  | true,.matrix fs => decide (fs = [.numeric,.casing])
  | _,_ => false

def Passed : Bool → Program → Prop
  | false,.omitted xs expected yes =>
    xs = extensions.map Extension.suffix ∧ expected = true ∧ yes = true ∧
    (∀ b, Numeric sample b) ∧
    ∀ (b : Base) (d : Data) (f : Features), Numeric d b → f.numeric = true →
      ∀ e ∈ extensions, Intl.CollatorRequested.Outcome b d f e
  | true,.matrix fs =>
    fs = [.numeric,.casing] ∧
    (∀ b, ∀ f ∈ fs, Available sample b f) ∧
    ∀ (b : Base) (d : Data) (m : Features), ∀ f ∈ fs,
      Available d b f → f.axis.visible m = true → Complete d b f m
  | _,_ => False

theorem verified {options p} (ok : verify options p = true) : Passed options p := by
  cases p with
  | omitted xs a b =>
    cases options
    · rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
      exact ⟨of_decide_eq_true ok.1.1,ok.1.2,ok.2,fun _ => ⟨rfl,rfl⟩,
        fun _ _ _ d yes e _ => answers d yes e⟩
    · cases ok
  | matrix fields =>
    cases options
    · cases ok
    · rw [verify] at ok
      exact ⟨of_decide_eq_true ok,fun b f _ => possible b f,fun _ _ _ _ _ => complete⟩

end JsProof.Test262.IntlCollatorRequested
