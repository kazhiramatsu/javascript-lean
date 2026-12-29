import NumberOrder

/-! ECMA-262 2025 §§21.3.2.10, 16, 29 and 36.
Use integer units of 2^(-1074). For every finite nonintegral
binary64 input both adjacent integers are exactly representable. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Values.MathIntegral
open Binary64 (unit units infinity integerMagnitude)

def scale : Nat := 2^1074

theorem fractional_bound {m : Nat} (fraction : units m % scale ≠ 0) :
    units m / scale < 2^52 := by
  cases Nat.lt_or_ge m (1075*unit) with
  | inl less =>
    have lt := (Binary64.units_lt _ _).mpr less
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < scale)).mpr
    exact lt
  | inr ge =>
    have exp : 1075 ≤ m / unit := (Nat.le_div_iff_mul_le (by decide : 0 < unit)).mpr ge
    have pos : m / unit ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) exp)
    have large : 1074 ≤ m / unit - 1 := Nat.sub_le_sub_right exp 1
    apply False.elim
    apply fraction
    rw [units]
    dsimp only
    rw [ite_eq_right pos]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 large) _)

theorem nearby {x : Number} {s : Bool} {n : Nat}
    (read : x.finiteUnits = some (s,n)) (fraction : n % scale ≠ 0) :
    n / scale + 1 ≤ 2^53 := by
  cases x with
  | nan => cases read
  | signed sign m =>
    rw [Number.finiteUnits] at read
    by_cases ok : m.val < infinity
    · rw [ite_eq_left ok] at read
      cases read
      exact Nat.le_trans (fractional_bound (m := m.val) fraction) (by decide : 2^52 ≤ 2^53)
    · rw [ite_eq_right ok] at read; cases read

def encode (s : Bool) (n : Nat) := Number.fromMagnitude s (integerMagnitude n)

theorem signed_exact (s : Bool) {n : Nat} (small : n ≤ 2^53) :
    (encode s n).finiteUnits = some (s,n*scale) := by
  obtain ⟨limit,eq⟩ := Binary64.integer_exact small
  rw [encode,Number.fromMagnitude,dite_eq_left (Nat.le_of_lt limit),
    Number.finiteUnits,ite_eq_left limit,eq]
  rfl

inductive Mode where
  | ceil | floor | round | trunc
  deriving Repr, Lean.ToExpr

def up (s : Bool) (r : Nat) : Mode → Bool
  | .ceil => !s
  | .floor => s
  | .round => if s then decide (scale-r < r) else decide (scale-r ≤ r)
  | .trunc => false

def choose (m : Mode) (s : Bool) (n : Nat) :=
  if up s (n%scale) m then n/scale + 1 else n/scale

def eval (m : Mode) (x : Number) : Number :=
  match x.finiteUnits with
  | none => x
  | some (s,n) => if n%scale = 0 then x else encode s (choose m s n)

end JsProof.Values.MathIntegral
