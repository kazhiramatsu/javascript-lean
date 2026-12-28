import ObjectDateUpdate

/-!
A Date setter consumes a binary64 Number. The supported conversion
distinguishes exact integer milliseconds from non-finite values. For
this projection all non-finite inputs yield an invalid time. Other
finite Numbers require a separate fractional conversion rule.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

open Values
set_option exponentiation.threshold 4096

def Epoch.value : Epoch → Value
  | .invalid => .primitive (.number .nan)
  | .finite n => .primitive (.number (.ofInt n))

def Epoch.safe : Epoch → Bool
  | .invalid => true
  | .finite n => decide (n.natAbs ≤ 2^53)

def fromNumber (x : Number) : Option Epoch :=
  match x.finiteUnits with
  | none => some .invalid
  | some (negative,u) =>
    if u % 2^1074 = 0 then
      let m := Int.ofNat (u / 2^1074)
      some (.finite (if negative then -m else m))
    else none

def numeric : Coerce S
  | .primitive (.number n),w => (fromNumber n).map fun x => (.normal x,w)
  | .primitive .undef,w => some (.normal .invalid,w)
  | _,_ => none

theorem from_exact {z : Int} (small : z.natAbs ≤ 2^53) :
    fromNumber (.ofInt z) = some (.finite z) := by
  rw [fromNumber,Number.int_exact small]
  dsimp only
  rw [Nat.mul_mod_left,ite_eq_left rfl,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  cases z with
  | ofNat n =>
    have h : ¬ Int.ofNat n < 0 := Int.not_lt_of_ge (Int.natCast_nonneg _)
    rw [decide_eq_false h]
    rfl
  | negSucc n =>
    rw [decide_eq_true (Int.negSucc_lt_zero n)]
    rfl

theorem numeric_exact {x : Epoch} (small : x.safe = true) (w : World S) :
    numeric x.value w = some (.normal x,w) := by
  cases x with
  | invalid => rfl
  | finite n =>
    rw [Epoch.value,numeric,from_exact (of_decide_eq_true small)]
    rfl

theorem numeric_many {xs : List Epoch} (small : xs.all Epoch.safe = true) (w : World S) :
    Converts numeric (xs.map Epoch.value) w (.normal xs) w := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at small
    exact .more (numeric_exact small.1 w) (ih small.2)

end JsProof.Objects.Dates
