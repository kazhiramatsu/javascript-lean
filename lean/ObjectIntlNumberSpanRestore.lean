import ObjectIntlNumberSpanSplit

/-!
ECMA-402 §16.5.21's non-ambiguity postcondition within the modeled
positive-endpoint domain. The exact hypothesis covers both distinct
and equal-after-rounding inputs. No cross-plan injectivity is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberSpan
open Values (Text)
open Sign (Parts)

def separated (l : Site) (p : Plan) (a b : Parts) :=
  excludes (first l p) (numeralText a) &&
    decide ((render (pair true l p a b)).head? ≠ some 126)

theorem different (l p) (a : Parts) {c d}
    (distinct : separated l p c d = true) :
    render (approx l p a) ≠ render (pair true l p c d) := by
  rw [separated,Bool.and_eq_true,decide_eq_true_eq] at distinct
  intro eq
  exact distinct.2 ((congrArg List.head? eq).symm.trans rfl)

theorem expand (l p a b) :
    render (pair false l p a b) =
      numeralText (lead l p) ++ numeralText a ++ numeralText (trail l p) ++
      render [separator l p] ++ numeralText (lead l p) ++ numeralText b ++
      numeralText (trail l p) := by
  unfold pair
  rw [join,join,join,join,join,join,marked,marked,marked,marked,marked,marked]
  rfl

theorem unambiguous {l p a b c d}
    (xs : separated l p a b = true) (ys : separated l p c d = true)
    (sameOutput : render (output true l p a b) = render (output true l p c d)) :
    render (output false l p a b) = render (output false l p c d) := by
  unfold output at sameOutput ⊢
  by_cases firstEq : same l p a b = true
  · rw [ite_eq_left firstEq] at sameOutput ⊢
    by_cases secondEq : same l p c d = true
    · rw [ite_eq_left secondEq] at sameOutput ⊢
      exact sameOutput
    · rw [ite_eq_right secondEq] at sameOutput
      exact False.elim (different _ _ _ ys sameOutput)
  · rw [ite_eq_right firstEq] at sameOutput ⊢
    by_cases secondEq : same l p c d = true
    · rw [ite_eq_left secondEq] at sameOutput
      exact False.elim (different _ _ _ xs sameOutput.symm)
    · rw [ite_eq_right secondEq] at sameOutput ⊢
      rw [separated,Bool.and_eq_true] at xs ys
      obtain ⟨aEq,bEq⟩ := recover xs.1 ys.1 sameOutput
      rw [expand,expand,aEq,bEq]

end JsProof.Objects.Intl.NumberSpan
