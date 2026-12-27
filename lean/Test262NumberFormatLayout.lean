import Test262NumberFormatDigits

/-!
Formatting of a finite nonzero magnitude. The sign is added outside
this module. Fixed notation rounds to a grid indexed by the count of
fractional digits. Precision uses the exponent of the rounded result,
including carries across the fixed and exponential notation thresholds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values
open Values.Binary64 NumberText
set_option exponentiation.threshold 4096
open BigIntRadix (Digits)
open Decimal (scale)

def zeros (n : Nat) := List.replicate n 48

def point (ds : Text) (i : Nat) : Text :=
  if ds.length ≤ i then ds ++ zeros (i-ds.length)
  else ds.take i ++ 46 :: ds.drop i

def fixed (ds : Text) (f : Nat) : Text :=
  let padded := zeros (f+1-ds.length) ++ ds
  point padded (padded.length - f)

def scientific (ds : Text) (e : Int) : Text :=
  (match ds with
   | a::b::rest => a :: 46 :: b :: rest
   | _ => ds) ++ [101,if e < 0 then 45 else 43] ++ decimal e.natAbs

def positional (ds : Text) (e : Int) : Text :=
  if e < 0 then [48,46] ++ zeros (e.natAbs - 1) ++ ds else point ds (e.toNat+1)

def either (exp : Bool) (limit : Nat) (ds : Text) (e : Int) : Text :=
  if exp || decide (e < -6 ∨ (limit : Int) ≤ e)
  then scientific ds e else positional ds e

def exponent (r : Pair) (f : Nat) : Int := Int.ofNat (r.power+f) - 1074

def fixedCoeff (m f : Nat) := round (exactValue m) (10^(1074-f))

def Fixed (m f : Nat) (ds : Text) : Prop :=
  ∃ n, Closest (exactValue m) (10^(1074-f)) n ∧ Digits 10 n ds

def Precise (m f : Nat) (ds : Text) (e : Int) : Prop :=
  ∃ r, Significant (exactValue m) f r ∧ Digits 10 r.coefficient ds ∧
    ds.length = f+1 ∧ e = exponent r f

def Short (m : Nat) (ds : Text) (e : Int) : Prop :=
  ∃ r, Unique m r ∧ Digits 10 r.coefficient ds ∧
    ds.length = order r.coefficient + 1 ∧ e = exponent r (order r.coefficient)

variable {m f k x a b : Nat} {ds : Text} {e : Int}

theorem fixed_digits : Fixed m f (decimal (fixedCoeff m f)) :=
  ⟨_,rounded _ (ten_pos _),decimal_digits _⟩

theorem Fixed.only (ok : Fixed m f ds) : ds = decimal (fixedCoeff m f) := by
  obtain ⟨n,closest,digits⟩ := ok
  have eq : fixedCoeff m f = n := (round_iff (ten_pos _)).mpr closest
  rw [eq]
  exact digits.unique (decimal_digits n)

theorem fixed_size (ds : Text) (f : Nat) :
    (zeros (f+1-ds.length) ++ ds).length ≥ f+1 := by
  rw [List.length_append,zeros,List.length_replicate]
  rcases Nat.le_total ds.length (f+1) with le|ge
  · exact Nat.le_of_eq (Nat.sub_add_cancel le).symm
  exact Nat.le_trans ge (Nat.le_add_left _ _)

theorem Prefer.unscale (pos : 0 < k) (h : Prefer (x*k) (a*k) (b*k)) : Prefer x a b := by
  rw [Prefer,scaled_distance,scaled_distance] at h
  rcases h with lt|⟨eq,le⟩
  · exact .inl (Nat.lt_of_not_ge (fun opp => Nat.not_lt_of_le (Nat.mul_le_mul_right _ opp) lt))
  exact .inr ⟨Nat.eq_of_mul_eq_mul_right pos eq,Nat.le_of_mul_le_mul_right le pos⟩

/-- For the original binary64 rational units(m) / 2^1074, the
    coefficient is nearest after multiplying by 10^f. -/
theorem fixed_nearest (m : Nat) (limit : f ≤ 100) :
    Closest (units m * 10^f) scale (fixedCoeff m f) := by
  intro j
  have scaled := ((rounded (exactValue m) (ten_pos (1074-f))) j).scale (ten_pos f)
  rw [Nat.mul_assoc _ (10^(1074-f)),Nat.mul_assoc j,← Nat.pow_add,
    Nat.sub_add_cancel (Nat.le_trans limit (by decide : 100 ≤ 1074)),
    ← subnormal_scaling,← Nat.mul_assoc _ scale,← Nat.mul_assoc j] at scaled
  unfold exactValue Decimal.point at scaled
  rw [Nat.mul_right_comm (units m)] at scaled
  exact Prefer.unscale factor_positive scaled

theorem precise_digits (pos : 0 < m) (limit : f ≤ 100) :
    Precise m f (decimal (significant m f).coefficient) (exponent (significant m f) f) := by
  have sig := significant_nearest pos limit
  exact ⟨_,sig,sig.digits.1,sig.digits.2.1,rfl⟩

theorem Precise.only (pos : 0 < m) (limit : f ≤ 100) (ok : Precise m f ds e) :
    ds = decimal (significant m f).coefficient ∧ e = exponent (significant m f) f := by
  obtain ⟨_,sig,digits,_,rfl⟩ := ok
  cases sig.only (significant_nearest pos limit)
  exact ⟨digits.unique (decimal_digits _),rfl⟩

theorem short_digits {r : Pair} (pos : 0 < m) (bound : m < infinity)
    (ok : shortest? m = some r) :
    Short m (decimal r.coefficient) (exponent r (order r.coefficient)) := by
  have exact := shortest_unique pos bound ok
  exact ⟨_,exact,decimal_digits _,digit_count (order_valid exact.1.1) (decimal_digits _),rfl⟩
end JsProof.Test262.NumberFormat
