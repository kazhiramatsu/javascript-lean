import NumberOrder

/-!
ECMA-262 (2025) §23.2.4.7, default numeric comparison. Collapse all
NaN payloads. Put NaN above positive infinity. Split the two zeros while
retaining the primitive strict ordering on every other pair.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Order
open Values

open Binary64 (infinity signedCode signedCode_eq)

def ordinal : Number → Int
  | .nan => Int.ofNat (infinity + 1)
  | .signed true m => (-(m.val : Int)) - 1
  | .signed false m => Int.ofNat m.val

def Less (x y : Number) :=
  (x ≠ .nan ∧ y = .nan) ∨ x.lt y = true ∨ x = .negZero ∧ y = .posZero

variable {x y : Number}

private theorem mixed (a b : Nat) : -(a : Int) - 1 < b :=
  Int.lt_of_lt_of_le (Int.sub_lt_self _ Int.zero_lt_one)
    (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg a)) (Int.natCast_nonneg b))

theorem below_nan (hx : x ≠ .nan) : ordinal x < ordinal .nan := by
  cases x with
  | nan => exact False.elim (hx rfl)
  | signed s m =>
    cases s with
    | false => exact Int.ofNat_lt.mpr m.isLt
    | true => exact mixed _ _

theorem increasing (cmp : x.lt y = true) : ordinal x < ordinal y := by
  obtain ⟨hn,hm,lt⟩ := (Number.lt_iff x y).mp cmp
  cases x with
  | nan => exact False.elim (hn rfl)
  | signed s a =>
    cases y with
    | nan => exact False.elim (hm rfl)
    | signed t b =>
      cases s <;> cases t
      · exact lt
      · exact False.elim (Int.not_lt_of_ge
          (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg b.val))
            (Int.natCast_nonneg a.val)) lt)
      · exact mixed _ _
      · exact Int.sub_lt_sub_right lt 1

theorem zeros : ordinal .negZero < ordinal .posZero := mixed 0 0

theorem ordered (below : Less x y) : ordinal x < ordinal y := by
  rcases below with ⟨valid,rfl⟩ | lt | ⟨rfl,rfl⟩
  · exact below_nan valid
  · exact increasing lt
  · exact zeros

theorem tied_rank (hx : x ≠ .nan) (hy : y ≠ .nan) (tie : x.rank = y.rank) :
    x = y ∨ (x = .negZero ∧ y = .posZero) ∨ (x = .posZero ∧ y = .negZero) := by
  cases x with
  | nan => exact False.elim (hx rfl)
  | signed s a =>
    cases y with
    | nan => exact False.elim (hy rfl)
    | signed t b =>
      rcases (signedCode_eq s t a.val b.val).mp tie with pair | pair
      · exact .inl (Number.signed.injEq .. |>.mpr ⟨pair.1,Fin.ext pair.2⟩)
      have za : a = 0 := Fin.ext pair.1
      have zb : b = 0 := Fin.ext pair.2
      subst a b
      cases s <;> cases t
      · exact .inl rfl
      · exact .inr (.inr ⟨rfl,rfl⟩)
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inl rfl

theorem compare (x y : Number) : x = y ∨ Less x y ∨ Less y x := by
  by_cases hx : x = .nan
  · by_cases hy : y = .nan
    · exact .inl (hx.trans hy.symm)
    · exact .inr (.inr (.inl ⟨hy,hx⟩))
  by_cases hy : y = .nan
  · exact .inr (.inl (.inl ⟨hx,hy⟩))
  rcases Int.lt_trichotomy x.rank y.rank with lt | eq | gt
  · exact .inr (.inl (.inr (.inl ((Number.lt_iff x y).mpr ⟨hx,hy,lt⟩))))
  · rcases tied_rank hx hy eq with same | a | b
    · exact .inl same
    · exact .inr (.inl (.inr (.inr a)))
    · exact .inr (.inr (.inr (.inr b.symm)))
  · exact .inr (.inr (.inr (.inl ((Number.lt_iff y x).mpr ⟨hy,hx,gt⟩))))

theorem ordinal_lt : ordinal x < ordinal y ↔ Less x y := by
  refine ⟨fun strict => ?_,ordered⟩
  rcases compare x y with rfl | below | above
  · exact False.elim (Int.lt_irrefl _ strict)
  · exact below
  · exact False.elim (Int.lt_asymm strict (ordered above))

theorem ordinal_eq : ordinal x = ordinal y ↔ x = y := by
  refine ⟨fun eq => ?_,congrArg ordinal⟩
  rcases compare x y with same | below | above
  · exact same
  · exact False.elim (Int.ne_of_lt (ordered below) eq)
  · exact False.elim (Int.ne_of_lt (ordered above) eq.symm)

end JsProof.Objects.TypedArrays.Order
