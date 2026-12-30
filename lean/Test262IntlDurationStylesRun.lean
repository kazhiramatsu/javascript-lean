import Test262IntlDurationStylesRead
import Test262IntlDurationStylesQueries
import Test262IntlDurationStylesCompletion

/-!
Both values of the locale hour-cycle bit are checked for every successful constructor. The only fixed conflict program is already proved by allConflicts. Each iteration uses independent fresh frames except for the shared mutable options in that program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


def joined (t : Trial) := t.test false && t.test true

def verify (helpers : Bool) : Program → Bool
  | .digits xs => !helpers && !xs.isEmpty && xs.all (fun x => joined (precision x))
  | .defaults => !helpers && numericLike.all (fun f => joined (hours f))
  | .keys names => helpers && joined (listedKeys names)
  | .conflict => !helpers

def Passed (helpers : Bool) : Program → Prop
  | .digits xs => helpers = false ∧ xs.isEmpty = false ∧
      ∀ x ∈ xs, ∀ two, (precision x).Passed two
  | .defaults => helpers = false ∧ ∀ f ∈ numericLike, ∀ two, (hours f).Passed two
  | .keys names => helpers = true ∧ ∀ two, (listedKeys names).Passed two
  | .conflict => helpers = false ∧ Finished commands (.text (Intl.Options.ascii "2-digit")) ∧ ∃ out,
      Executed start (Intl.Digits.Access.literal []) commands out

theorem both {t : Trial} (ok : joined t = true) : ∀ two, t.Passed two := by
  rw [joined,Bool.and_eq_true] at ok
  intro two
  cases two
  · exact passed ok.1
  · exact passed ok.2

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  cases p with
  | digits xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at ok
    exact ⟨ok.1.1,ok.1.2,fun _ mem => both ((checked_all _ xs).mp ok.2 _ mem)⟩
  | conflict =>
    rw [verify,Bool.not_eq_true'] at ok
    exact ⟨ok,completion,allConflicts⟩
  | defaults =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,fun _ mem => both ((checked_all _ _).mp ok.2 _ mem)⟩
  | keys =>
    rw [verify,Bool.and_eq_true] at ok
    exact ⟨ok.1,both ok.2⟩

end JsProof.Test262.IntlDurationStyles
