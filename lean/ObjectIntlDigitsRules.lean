import ObjectIntlDigits

/-!
The first failing operation determines both the exception kind
and the observation boundary. Unused fraction fields in significance
mode are read earlier but are not subject to numeric validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits
variable {a : Input} {d : Limits}

theorem positive {b : Bool} (ok : b ≠ false) : b = true := by
  cases b
  · exact False.elim (ok rfl)
  · rfl

def Accepts (a : Input) := Allowed 1 5000 a.increment ∧ a.step ∈ increments

theorem listed {n : Nat} {xs : List Nat} : xs.any (fun y => decide (n = y)) = true ↔ n ∈ xs := by
  induction xs with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons x xs ih =>
    change (decide (n = x) || xs.any (fun y => decide (n = y))) = true ↔ _
    rw [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]

theorem accepts_iff : a.accepts = true ↔ Accepts a := by
  rw [Input.accepts,Bool.and_eq_true,valid_iff,listed]
  exact Iff.rfl

def Significant (a : Input) := a.needSD = true →
  Allowed 1 21 a.first ∧ Allowed a.significant.low 21 a.last

def Fractions (a : Input) := a.needFD = true →
  Allowed 0 100 a.low ∧ Allowed 0 100 a.high ∧
  ∀ l u, a.low = some l → a.high = some u → rounded l ≤ rounded u

def Compatible (a : Input) := a.step ≠ 1 → a.needSD = false

def EqualDigits (a : Input) (d : Limits) :=
  a.step ≠ 1 → (a.fraction d).low = (a.fraction d).high

theorem sig_iff : ¬ (a.needSD && !a.goodSD) = true ↔ Significant a := by
  rw [Bool.and_eq_true,Bool.not_eq_true']
  unfold Significant
  have yes : a.goodSD = true ↔ Allowed 1 21 a.first ∧ Allowed a.significant.low 21 a.last := by
    rw [Input.goodSD,Bool.and_eq_true,valid_iff,valid_iff]
  constructor
  · exact fun no used => yes.mp (positive (fun bad => no ⟨used,bad⟩))
  · rintro ok ⟨used,bad⟩
    cases (yes.mpr (ok used)).symm.trans bad

theorem bounds : a.goodFD = true ↔
    Allowed 0 100 a.low ∧ Allowed 0 100 a.high ∧
    ∀ l u, a.low = some l → a.high = some u → rounded l ≤ rounded u := by
  rw [Input.goodFD,Bool.and_eq_true,Bool.and_eq_true,valid_iff,valid_iff]
  constructor
  · rintro ⟨⟨low,high⟩,last⟩
    refine ⟨low,high,?_⟩
    intro l u left right
    rw [left,right] at last
    exact of_decide_eq_true last
  · rintro ⟨low,high,last⟩
    refine ⟨⟨low,high⟩,?_⟩
    cases left : a.low with
    | none => rfl
    | some l =>
      cases right : a.high with
      | none => rfl
      | some u => exact decide_eq_true (last l u left right)

theorem fd_iff : ¬ (a.needFD && !a.goodFD) = true ↔ Fractions a := by
  rw [Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · exact fun no used => bounds.mp (positive (fun bad => no ⟨used,bad⟩))
  · rintro ok ⟨used,bad⟩
    cases (bounds.mpr (ok used)).symm.trans bad

theorem compatible_iff :
    ¬ (a.step ≠ 1 ∧ a.needSD = true) ↔ Compatible a := by
  constructor
  · exact fun no inc => Bool.eq_false_iff.mpr (fun yes => no ⟨inc,yes⟩)
  · rintro ok ⟨inc,bad⟩
    cases (ok inc).symm.trans bad

theorem equal_iff :
    ¬ (a.step ≠ 1 ∧ (a.fraction d).low ≠ (a.fraction d).high) ↔ EqualDigits a d := by
  constructor
  · intro no inc
    by_cases eq : (a.fraction d).low = (a.fraction d).high
    · exact eq
    · exact False.elim (no ⟨inc,eq⟩)
  · rintro ok ⟨inc,bad⟩
    exact bad (ok inc)

inductive Evaluated (a : Input) (d : Limits) : Except Reason Parts → Prop where
  | increment : ¬ Accepts a → Evaluated a d (.error .increment)
  | significant : Accepts a → ¬ Significant a → Evaluated a d (.error .significant)
  | fraction : Accepts a → Significant a → ¬ Fractions a → Evaluated a d (.error .fraction)
  | kind : Accepts a → Significant a → Fractions a →
      ¬ Compatible a → Evaluated a d (.error .kind)
  | unequal : Accepts a → Significant a → Fractions a → Compatible a →
      ¬ EqualDigits a d → Evaluated a d (.error .equalDigits)
  | done : Accepts a → Significant a → Fractions a → Compatible a →
      EqualDigits a d → Evaluated a d (.ok (a.parts d))

theorem classified (a : Input) (d : Limits) : Evaluated a d (check a d) := by
  rw [check]
  split
  · next bad =>
    rw [Bool.not_eq_true'] at bad
    exact .increment (fun yes => by cases (accepts_iff.mpr yes).symm.trans bad)
  next ok =>
    rw [Bool.not_eq_true'] at ok
    have acc := accepts_iff.mp (positive ok)
    split
    · next bad => exact .significant acc (fun yes => sig_iff.mpr yes bad)
    next good =>
      have sig := sig_iff.mp good
      split
      · next bad => exact .fraction acc sig (fun yes => fd_iff.mpr yes bad)
      next yes =>
        have fd := fd_iff.mp yes
        split
        · next bad => exact .kind acc sig fd (fun h => compatible_iff.mpr h bad)
        next valid =>
          have compatible := compatible_iff.mp valid
          split
          · next bad => exact .unequal acc sig fd compatible (fun h => equal_iff.mpr h bad)
          next done => exact .done acc sig fd compatible (equal_iff.mp done)

theorem evaluated {x} (ok : check a d = x) : Evaluated a d x := ok ▸ classified a d

end JsProof.Objects.Intl.Digits
