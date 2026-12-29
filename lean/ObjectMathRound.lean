import ObjectMathIntegral

/-! The relation bounds a finite noninteger by consecutive integer
magnitudes, compares their distances and requires the exact output
encoding, including its sign on a rounded zero. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Values.MathIntegral
open Binary64 (units infinity)

theorem finite_data {x : Number} {s n} (read : x.finiteUnits = some (s,n)) :
    ∃ m, x = .signed s m ∧ units m.val = n := by
  cases x with
  | nan => cases read
  | signed sign m =>
    rw [Number.finiteUnits] at read
    by_cases ok : m.val < infinity
    · rw [ite_eq_left ok] at read
      cases read
      exact ⟨m,rfl,rfl⟩
    · rw [ite_eq_right ok] at read; cases read

theorem unique_units {x y : Number} {s n} (a : x.finiteUnits = some (s,n))
    (b : y.finiteUnits = some (s,n)) : x = y := by
  obtain ⟨u,rfl,left⟩ := finite_data a
  obtain ⟨v,rfl,right⟩ := finite_data b
  apply congrArg (Number.signed s)
  apply Fin.ext
  cases Nat.lt_trichotomy u.val v.val with
  | inl lt =>
    exact False.elim ((Nat.ne_of_lt ((Binary64.units_lt _ _).mpr lt)) (left.trans right.symm))
  | inr rest =>
    cases rest with
    | inl eq => exact eq
    | inr gt =>
      exact False.elim ((Nat.ne_of_lt ((Binary64.units_lt _ _).mpr gt)) (right.trans left.symm))

def Picks (negative : Bool) (below above : Nat) (higher : Bool) : Mode → Prop
  | .ceil => higher = !negative
  | .floor => higher = negative
  | .trunc => higher = false
  | .round =>
    if higher then above < below ∨ (above = below ∧ negative = false)
    else below < above ∨ (above = below ∧ negative = true)

theorem choice_iff (m : Mode) (s : Bool) (r : Nat) (b : Bool) :
    Picks s r (scale-r) b m ↔ up s r m = b := by
  cases m with
  | ceil | floor | trunc => exact eq_comm
  | round =>
    cases Nat.lt_trichotomy (scale-r) r with
    | inl lt =>
      have ne := Nat.ne_of_lt lt
      have notLt := Nat.not_lt.mpr (Nat.le_of_lt lt)
      cases s <;> cases b <;>
        simp only [Picks, up, lt, notLt, ne, Nat.le_of_lt lt, decide_true,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, or_false]
    | inr rest =>
      cases rest with
      | inl eq =>
        cases s <;> cases b <;>
          simp only [Picks, up, eq, Nat.lt_irrefl, Nat.le_refl, decide_true, decide_false,
            Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_and, false_or]
      | inr gt =>
        have ne := (Nat.ne_of_lt gt).symm
        have notLt := Nat.not_lt.mpr (Nat.le_of_lt gt)
        have notLe := Nat.not_le.mpr gt
        cases s <;> cases b <;>
          simp only [Picks, up, gt, notLt, ne, notLe, decide_false, Bool.false_eq_true,
            Bool.true_eq_false, ↓reduceIte, false_and, or_false]

inductive Rounded (m : Mode) (x : Number) : Number → Prop where
  | nonfinite (input : x.finiteUnits = none) : Rounded m x x
  | integral (input : x.finiteUnits = some (s,n)) (whole : n%scale = 0) : Rounded m x x
  | between (input : x.finiteUnits = some (s,n)) (part : n%scale ≠ 0)
      (bounds : n/scale * scale < n ∧ n < (n/scale + 1) * scale)
      (pick : Picks s (n%scale) (scale-n%scale) b m)
      (out : y.finiteUnits = some (s,(if b then n/scale + 1 else n/scale) * scale)) :
      Rounded m x y

theorem bounded {n : Nat} (part : n%scale ≠ 0) :
    n/scale * scale < n ∧ n < (n/scale + 1) * scale := by
  have split : n/scale * scale + n%scale = n := by
    rw [Nat.mul_comm,Nat.div_add_mod]
  constructor
  · have lower : n/scale * scale < n/scale * scale + n%scale :=
      Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero part)
    rw [split] at lower
    exact lower
  · rw [Nat.succ_mul]
    have upper := Nat.add_lt_add_left (Nat.mod_lt n (by decide : 0 < scale)) (n/scale*scale)
    rw [split] at upper
    exact upper

theorem eval_iff (m : Mode) (x y : Number) : eval m x = y ↔ Rounded m x y := by
  constructor
  · rintro rfl
    rw [eval]
    cases read : x.finiteUnits with
    | none => exact .nonfinite read
    | some pair =>
      obtain ⟨s,n⟩ := pair
      dsimp only
      by_cases part : n%scale = 0
      · rw [ite_eq_left part]; exact .integral read part
      · rw [ite_eq_right part]
        have safe := nearby read part
        have bound : choose m s n ≤ 2^53 := by
          rw [choose]
          cases up s (n%scale) m
          · exact Nat.le_of_succ_le safe
          · exact safe
        exact .between read part (bounded part) ((choice_iff m s (n%scale) _).mpr rfl)
          (signed_exact s bound)
  · intro ok
    cases ok with
    | nonfinite read => rw [eval,read]
    | integral read whole => rw [eval,read]; dsimp only; rw [ite_eq_left whole]
    | @between s n b _ read part _ pick result =>
      rw [eval,read]
      dsimp only
      rw [ite_eq_right part]
      have safe := nearby read part
      have exactBound : choose m s n ≤ 2^53 := by
        rw [choose]
        cases up s (n%scale) m
        · exact Nat.le_of_succ_le safe
        · exact safe
      apply unique_units (signed_exact s exactBound)
      rw [choose,(choice_iff m _ _ _).mp pick]
      exact result

end JsProof.Values.MathIntegral
