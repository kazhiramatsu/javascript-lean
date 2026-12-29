import Test262MathSqrtSearch

/-!
A total Number-to-Number operation, preserving either signed zero and positive infinity. Negative nonzero magnitudes, including negative infinity, produce NaN. The table checker covers all finite nonnegative magnitudes and is equivalent to the exact global specification on that domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)

abbrev Magnitude := Fin (infinity+1)

def root (x : Number) : Number :=
  match x with
  | .nan => .nan
  | .signed true m => if m.val = 0 then x else .nan
  | .signed false m =>
    if h : m.val < infinity then
      .signed false ⟨rank m.val,Nat.lt_succ_of_le (Nat.le_of_lt (nearest h).1)⟩
    else x

def Exact (x y : Number) : Prop :=
  match x with
  | .nan => y = Number.nan
  | .signed true m => if m.val = 0 then y = x else y = Number.nan
  | .signed false m =>
    if m.val = 0 ∨ m.val = infinity then y = x
    else ∃ n : Magnitude, y = Number.signed false n ∧ Nearest m.val n.val

theorem rank_zero : rank 0 = 0 :=
  (verify_rank (by decide : 0 < infinity)).mp (by decide +kernel)

theorem positive {m : Magnitude} (finite : m.val < infinity) :
    root (.signed false m) =
      .signed false ⟨rank m.val,Nat.lt_succ_of_le (Nat.le_of_lt (nearest finite).1)⟩ := by
  rw [root,dite_eq_left finite]

theorem exact_iff : root x = y ↔ Exact x y := by
  cases x with
  | nan => exact eq_comm
  | signed s m =>
    cases s with
    | true =>
      rw [root,Exact]
      split <;> exact eq_comm
    | false =>
      rw [Exact]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m.isLt) with end_|finite
      · rw [root,dite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq end_.symm)),ite_eq_left (.inr end_)]
        exact eq_comm
      rw [positive finite]
      split
      next edge =>
        have zero := edge.resolve_right (Nat.ne_of_lt finite)
        have eq : rank m.val = m.val := by rw [zero,rank_zero]
        have same : (⟨rank m.val,Nat.lt_succ_of_le (Nat.le_of_lt (nearest finite).1)⟩ : Magnitude) = m :=
          Fin.ext eq
        rw [same]
        exact eq_comm
      next =>
        constructor
        · intro eq
          exact ⟨_,eq.symm,(nearest finite).best⟩
        · rintro ⟨n,rfl,yes⟩
          exact congrArg (Number.signed false) (Fin.ext ((nearest finite).best.unique yes))

def check : Number → Number → Bool
  | .signed false m,.signed false i => decide (m.val < infinity) && verify m.val i.val
  | _,_ => false

def NonnegativeFinite : Number → Prop
  | .signed false m => m.val < infinity
  | _ => False

theorem checked_finite {m : Magnitude} (finite : m.val < infinity) (i : Magnitude) :
    verify m.val i.val = true ↔ root (.signed false m) = .signed false i := by
  rw [verify_rank finite,positive finite]
  constructor
  · intro h
    exact congrArg (Number.signed false) (Fin.ext h)
  · intro h
    exact congrArg Fin.val (Number.signed.inj h).2

theorem check_iff : check x y = true ↔ NonnegativeFinite x ∧ Exact x y := by
  rw [← exact_iff]
  cases x with
  | nan => exact ⟨fun h => (by cases h),fun h => False.elim h.1⟩
  | signed s m =>
    cases s with
    | true => exact ⟨fun h => (by cases h),fun h => False.elim h.1⟩
    | false =>
      constructor
      · intro ok
        cases y with
        | nan => cases ok
        | signed t i =>
          cases t with
          | true => cases ok
          | false =>
            rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
            exact ⟨ok.1,(checked_finite ok.1 i).mp ok.2⟩
      · rintro ⟨finite,rfl⟩
        change m.val < infinity at finite
        rw [positive finite,check,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨finite,verify_iff.mpr (nearest finite)⟩

end JsProof.Test262.MathSqrt
