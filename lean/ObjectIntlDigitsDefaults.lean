import ObjectIntlDigitsRules

/-!
An explicit upper limit narrows a larger default minimum, irrespective
of implementation-supplied currency data. A non-unit rounding step
can never reach a successful result with unequal fraction bounds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits
open Values (Number)
open Constraint (Bounded)

def upper (x : Number) : Input := {high:=some x}

theorem currency {x : Number} (valid : Bounded 0 100 x) (n : Nat) :
    check (upper x) (.currency n) =
      .ok ⟨some ⟨min n (rounded x),rounded x⟩,none,1,.auto⟩ := by
  have allowed : Constraint.within 0 100 x = true := Constraint.within_iff.mpr valid
  have good : (upper x).goodFD = true := by
    change (true && Constraint.within 0 100 x && true) = true
    rw [allowed]
    rfl
  rw [check,good]
  rfl

theorem selectedUpper {x : Number} (valid : Bounded 0 100 x) (n : Nat) :
    ∃ limits, Evaluated (upper x) (.currency n) (.ok ⟨some limits,none,1,.auto⟩) ∧
      limits.low ≤ limits.high ∧ limits.high = rounded x :=
  ⟨_,evaluated (currency valid n),Nat.min_le_right _ _,rfl⟩

theorem single_step {a : Input} {d : Limits} {p : Parts}
    (ok : Evaluated a d (.ok p)) (other : a.step ≠ 1) :
    p.step ∈ increments ∧ p.significant = none ∧
      ∃ n, p.fraction = some ⟨n,n⟩ := by
  cases ok with
  | done inc _ _ req eq =>
    have no := req other
    have kept : a.needFD = true := by
      rw [Input.needSD,Bool.or_eq_false_iff] at no
      rw [Input.needFD,no.1]
      rfl
    refine ⟨inc.2,?_,(a.fraction d).high,?_⟩
    · unfold Input.parts; rw [no]; rfl
    · change (if a.needFD then some (a.fraction d) else none) = _
      rw [ite_eq_left kept]
      exact congrArg (fun n => some (Limits.mk n (a.fraction d).high)) (eq other)

end JsProof.Objects.Intl.Digits
