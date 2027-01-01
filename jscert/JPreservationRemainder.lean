import JPreservationArithmetic

/-!
The old remainder branch was already independent of native Float. Its
signed remainder and zero cases coincide with the shared implementation.
This comparison is limited to remainder. For the other four operations
the old definitions used Lean's separate Float.Model.
-/
namespace JsProof.JSCert.ExactArithmetic
open Concrete Values Test262
open Test262.Compound.ArithmeticNumber (run remainder)
open Decimal (ofRatio ofRatio_total ofRatio_zero scale)
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000

def previousRemainder (x y : Number) : T := Id.run do
  if !x.isFinite || y.isNaN || y.isZero then return num .nan
  if !y.isFinite then return num x
  let some (neg,u) := x.finiteUnits | return num .nan
  let some (_,v) := y.finiteUnits | return num .nan
  return num ((ofRatio neg (u%v) scale).getD .nan)

variable {x y : Number} {s : Bool} {m : Nat}

theorem sign_of_units (h : x.finiteUnits = some (s,m)) : ObjectBox.sign x = s := by
  cases x with
  | nan => cases h
  | signed neg n =>
    rw [Number.finiteUnits] at h
    split at h
    next =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact (Binary64.pack_fields neg (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ n.isLt)
        (by decide : Binary64.infinity < Binary64.signBit))).1
    next => cases h

theorem previous_finite (hx : x.finiteUnits = some (s,m))
    {t : Bool} {n : Nat} (hy : y.finiteUnits = some (t,n)) (yn : y.isNaN = false)
    (ynz : y.isZero = false) : math "mod" x y = previousRemainder x y := by
  have xf := (Number.finiteUnits_iff x).mp (by rw [hx]; rfl)
  have yf := (Number.finiteUnits_iff y).mp (by rw [hy]; rfl)
  have sign := sign_of_units hx
  rw [previousRemainder,xf,yn,ynz,yf,hx,hy]
  change math "mod" x y = num ((ofRatio s (m % n) NumberOps.scale).getD .nan)
  apply (math_iff .mod).mpr
  rw [run,remainder,xf,yn,ynz,yf,sign]
  cases eq : x.isZero
  · rw [NumberOps.numerator,NumberOps.numerator,hx,hy]
    obtain ⟨out,rounded⟩ := ofRatio_total s (m % n) NumberOps.scale_pos
    have abs (neg : Bool) (v : Nat) : (Binary64.signedCode neg v).natAbs = v := by
      cases neg <;> simp [Binary64.signedCode]
    simp only [Option.map_some,bind,Option.bind,abs,rounded,Option.getD_some,Bool.not_true,
      Bool.false_or,Bool.false_eq_true,↓reduceIte]
  · have zero := (Number.isZero_iff x).mp eq
    rcases zero with rfl | rfl
    all_goals
      have z := Prod.mk.inj (Option.some.inj hx)
      have z0 : 0 = m := z.2
      rw [← z.1,← z0,Nat.zero_mod,ofRatio_zero _ NumberOps.scale_pos]
      rfl

theorem remainder_preserved (x y : Number) : math "mod" x y = previousRemainder x y := by
  by_cases err : (!x.isFinite || y.isNaN || y.isZero) = true
  · rw [previousRemainder,ite_eq_left err]
    exact (math_iff .mod).mpr (by rw [run,remainder,ite_eq_left err]; rfl)
  simp only [Bool.or_eq_true,Bool.not_eq_true,not_or] at err
  obtain ⟨⟨xf,yn⟩,nz⟩ := err
  have finite : x.isFinite = true := by cases h : x.isFinite <;> rw [h] at xf <;> first | rfl | cases xf
  cases yf : y.isFinite
  · rw [previousRemainder,xf,yn,nz,yf]
    exact (math_iff .mod).mpr (by rw [run,remainder,xf,yn,nz,yf]; rfl)
  · obtain ⟨⟨s,m⟩,hx⟩ := Option.isSome_iff_exists.mp ((Number.finiteUnits_iff _).mpr finite)
    obtain ⟨⟨t,n⟩,hy⟩ := Option.isSome_iff_exists.mp ((Number.finiteUnits_iff _).mpr yf)
    exact previous_finite hx hy yn nz

end JsProof.JSCert.ExactArithmetic
