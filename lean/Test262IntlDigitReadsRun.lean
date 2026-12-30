import Test262IntlDigitReadsRead
import Test262IntlDigitReadsMethod

/-!
The getter frame is a local projection of the options access and
the mutable bindings captured by the closures. Service selection,
locale validation, option evaluation and result observations are
all required, including the failure preceding the successful call.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitReads
open Values Objects


open Intl.Digits.Getters (Mode)
open Intl.Options (ascii)
open IntlInvalidOptions.Scene (lists)
open IntlConstruction (calls)
open Intl.Locales (text)

def locale : Mode → Text
  | .significant => ascii "de"
  | .fraction => ascii "en"

structure Selected (m : Mode) : Prop where
  service : IntlConstruction.Selected .number (IntlConstruction.initial .number)
  normalized : ∀ (h : GeneratorMeta.Store),
    Intl.Canonical.collectInput lists h (text (locale m)) = some (.normal [locale m],
      (h.allocate (ArrayCallback.Dense.buffer (some 0) [text (locale m)])).2)

theorem selected (m : Mode) : Selected m := by
  refine ⟨IntlConstruction.selected (by rfl),?_⟩
  intro h
  exact Intl.Canonical.one calls IntlInvalidOptions.Scene.strings (by cases m <;> rfl)

def verify : Program → Bool
  | .method x y lo hi => IntlDigitOptions.abrupt (entries x) false && valid y lo hi
  | _ => true

def Passed : Program → Prop
  | .fractions => Selected .fraction ∧ Intl.Digits.Getters.Fractions
  | .flags => Selected .significant ∧ Intl.Digits.Getters.Significant
  | .method x y lo hi => IntlDigitOptions.Failed .missing (entries x) false ∧ Observed y lo hi

theorem verified {p} (ok : verify p = true) : Passed p := by
  cases p with
  | fractions => exact ⟨selected _,Intl.Digits.Getters.fractions⟩
  | flags => exact ⟨selected _,Intl.Digits.Getters.significant⟩
  | method x y lo hi =>
    rw [verify,Bool.and_eq_true] at ok
    exact ⟨IntlDigitOptions.failed _ ok.1,observed ok.2⟩
end JsProof.Test262.IntlDigitReads
