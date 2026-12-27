import Test262NumberText
import ObjectAssignPlan

/-! ECMA-262 (2025) §7.1.21. The exact UTF-16 spelling "-0" has its
own branch. A Symbol always follows ordinary lookup. Unsupported
numeric conversions stop the checker before prototype dispatch. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects
open Values (Number Text)

inductive Route where
  | ordinary
  | numeric (value : Number)
  deriving Repr, Lean.ToExpr, DecidableEq

def minusZero : Text := [45,48]

def route : Key → Option Route
  | .symbol _ => some .ordinary
  | .string s => do
    if s = minusZero then return .numeric .negZero
    let n ← NumericText.toNumber s
    let rendered ← NumberText.render n
    return if rendered = s then .numeric n else .ordinary

inductive Classified : Key → Route → Prop where
  | symbol {id : SymbolId} : Classified (.symbol id) .ordinary
  | minus : Classified (.string minusZero) (.numeric .negZero)
  | exact : s ≠ minusZero → NumericText.toNumber s = some n →
      NumberText.render n = some s → Classified (.string s) (.numeric n)
  | other : s ≠ minusZero → NumericText.toNumber s = some n →
      NumberText.render n = some actual → actual ≠ s → Classified (.string s) .ordinary

theorem Classified.run (ok : Classified key kind) : route key = some kind := by
  cases ok with
  | symbol | minus => rfl
  | exact different number printed =>
    rw [route,ite_eq_right different,number]
    dsimp only [Bind.bind,Option.bind]
    rw [printed];dsimp only;rw [ite_eq_left rfl];rfl
  | other different number printed differs =>
    rw [route,ite_eq_right different,number]
    dsimp only [Bind.bind,Option.bind]
    rw [printed];dsimp only;rw [ite_eq_right differs];rfl

theorem classified_iff : route key = some kind ↔ Classified key kind := by
  refine ⟨?_,Classified.run⟩
  intro yes
  cases key with
  | symbol => cases yes;exact .symbol
  | string s =>
    by_cases equal : s = minusZero
    · subst s;cases yes;exact .minus
    rw [route,ite_eq_right equal] at yes
    obtain ⟨n,num,rest⟩ := Assign.bind_some_iff.mp yes
    obtain ⟨printed,showed,last⟩ := Assign.bind_some_iff.mp rest
    by_cases same : printed = s
    · rw [ite_eq_left same] at last
      cases last
      exact .exact equal num (showed.trans (congrArg some same))
    · rw [ite_eq_right same] at last
      cases last
      exact .other equal num showed same

theorem Classified.unique (a : Classified key x) (b : Classified key y) : x = y :=
  Option.some.inj (a.run.symm.trans b.run)

theorem Classified.spelling (ok : Classified (.string s) (.numeric n)) :
    (s = minusZero ∧ n = .negZero) ∨
    (NumberText.spelling n = s ∧ NumericText.toNumber s = some n) := by
  cases ok with
  | minus => exact .inl ⟨rfl,rfl⟩
  | exact _ number printed => exact .inr ⟨(NumberText.render_iff.mp printed).1,number⟩

theorem Classified.noncanonical (ok : Classified (.string s) .ordinary) :
    s ≠ minusZero ∧ ∃ n, NumericText.toNumber s = some n ∧ NumberText.spelling n ≠ s := by
  cases ok with
  | other different number printed mismatch =>
    exact ⟨different,_,number,fun h => mismatch ((NumberText.render_iff.mp printed).1.symm.trans h)⟩

theorem Classified.negative_zero (ok : Classified (.string s) (.numeric .negZero)) :
    s = minusZero := by
  cases ok with
  | minus => rfl
  | exact _ number printed =>
    have same := Option.some.inj (number.symm.trans (NumberText.roundtrip printed))
    cases same

end JsProof.Test262.TypedArrayIndex
