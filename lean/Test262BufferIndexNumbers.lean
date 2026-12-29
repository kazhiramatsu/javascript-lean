import Test262BufferBuild

/-!
Unary sign and decimal exponent are part of the explicit binary64 rounding proof.
All finite magnitudes below one truncate to positive zero, including negative values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferIndex
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


open JsProof.Objects.ArraySearch

theorem subunit {x : Number} {sign : Bool} {units : Nat}
    (finite : x.finiteUnits = some (sign,units)) (less : units < 2^1074) :
    DataViews.toIndex x = .ok 0 := by
  apply DataViews.toIndex_iff.mpr
  rw [trunc_finite finite,Nat.div_eq_of_lt less]
  cases sign <;> exact ⟨rfl,Nat.zero_le _⟩

theorem below_minus_one {x : Number} {units : Nat}
    (finite : x.finiteUnits = some (true,units)) (atLeast : 2^1074 ≤ units) :
    DataViews.toIndex x = .error .rangeError := by
  have positive : 0 < units / 2^1074 :=
    (Nat.div_pos atLeast (Nat.pow_pos (by decide)))
  rw [DataViews.toIndex,trunc_finite finite]
  cases eq : units / 2^1074 with
  | zero => rw [eq] at positive;cases positive
  | succ => rfl

def fraction (negative : Bool) (n d : Nat) := Decimal.ofParts negative n (-(d : Int))

theorem exact_decimal {sign n d x} (valid : fraction sign n d = some x) :
    Decimal.Rounded sign n (10^d) x := by
  have result := ((Decimal.ofParts_iff ..).mp valid).2.2
  cases d with
  | zero =>
    change Decimal.Rounded sign (n*1) 1 x at result
    rw [Nat.mul_one] at result
    exact result
  | succ k =>
    change Decimal.Rounded sign (Decimal.parts n (.negSucc k)).1
      (Decimal.parts n (.negSucc k)).2 x at result
    exact result

theorem ordered_valueOf (r : Build.Request) (eq : r.length = .valueOf n) :
    number r (.object 0) (setup r) = some (.normal (.ofNat n),mark (setup r) .valueOf) := by
  obtain ⟨s,t,x,m⟩ := r
  change x = _ at eq
  subst x
  rfl

theorem ordered_toString (r : Build.Request) (eq : r.length = .toString n) :
    number r (.object 0) (setup r) =
      some (.normal (.ofNat n),mark (mark (setup r) .inherited) .toString) :=
  inherited _ eq

abbrev Program := BufferBuild.Program
abbrev run := BufferBuild.run
abbrev Runs := BufferBuild.Runs

theorem run_iff {mode p os} : run mode p = some os ↔ Runs mode p os :=
  BufferBuild.run_iff

end JsProof.Test262.BufferIndex
