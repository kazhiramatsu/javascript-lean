import Test262Binary
import Test262Reflexivity

/-!
For an if that only throws on a failed check, an alternative
if with the same shape succeeds exactly when both conditions
evaluate normally and are falsy, in order, with effects threaded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000

namespace JsProof.Test262.BinaryScript.ElseIf
open Objects Values
open JsProof.Test262.Compound.ArithmeticNumber (unsigned quotient)

theorem pair_iff {strict pre post a b first second more} :
    Runs strict (.rejectIf a first :: .rejectIf b second :: more) pre post ↔
      ∃ x mid y after, evaluate strict a pre = some (.ok x,mid) ∧ ObjectBox.truth x = false ∧
        evaluate strict b mid = some (.ok y,after) ∧ ObjectBox.truth y = false ∧
        Runs strict more after post := by
  constructor
  · intro ok
    cases ok with
    | next left tail =>
      cases tail with
      | next right rest =>
        obtain ⟨x,hx,fx⟩ := left
        obtain ⟨y,hy,fy⟩ := right
        exact ⟨x,_,y,_,hx,fx,hy,fy,rest⟩
  · rintro ⟨x,mid,y,after,hx,fx,hy,fy,rest⟩
    exact .next ⟨x,hx,fx⟩ (.next ⟨y,hy,fy⟩ rest)

theorem unsigned_zero (x y : Number) (vanishes : unsigned x = 0) :
    Compound.ArithmeticNumber.run x y .shl = some .posZero ∧
    Compound.ArithmeticNumber.run x y .ushr = some .posZero ∧
    quotient (.ofNat 1) .posZero = some .posInfinity := by
  constructor
  · rw [Compound.ArithmeticNumber.run,vanishes,Nat.zero_shiftLeft]
    rfl
  · constructor
    · rw [Compound.ArithmeticNumber.run,vanishes,Nat.zero_shiftRight]
      rfl
    · rfl

theorem exceptional :
    unsigned .nan = 0 ∧ unsigned .negInfinity = 0 ∧ unsigned .posInfinity = 0 ∧
    unsigned .negZero = 0 ∧ unsigned .posZero = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

def accepts (s : String) : Option Bool := do
  let ts ← (lexAll s).toOption
  let p ← parse false ts
  let q ← parse true ts
  pure (check false p && check true q)

example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = some true := by kernel_rfl
example : accepts "if ((Number.NaN << 0) !== +0) {throw new Test262Error('bad');} else if (1/(0 << 0) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = some true := by kernel_rfl
example : accepts "if ((Number.POSITIVE_INFINITY << 33) !== +0) {throw new Test262Error('bad');} else if (1/(Number.NEGATIVE_INFINITY << 1) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = some true := by kernel_rfl
example : accepts "if ((-0 >>> 2) !== +0) {throw new Test262Error('bad');} else\n/*ok*/if (1/(0 >>> 1) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = some true := by kernel_rfl
example : accepts "if ((Number.NaN << 4) !== +0) {throw new Test262Error('bad');} else { if (1/(Number.NaN << 4) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');} }" = some true := by kernel_rfl
example : accepts "var n=0;if ((n = 1) !== 1) {throw new Test262Error('bad');} else if (n !== 1) {throw new Test262Error('bad');}" = some true := by kernel_rfl
example : accepts "if ((2 >>> 1) !== +0) {throw new Test262Error('bad');} else if (1/(-0 >>> 0) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = some false := by kernel_rfl
example : accepts "if ((0 << 0) !== +0) {throw new Test262Error('bad');} else if (1/(1 << 0) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = some false := by kernel_rfl
example : accepts "if ((0 << 0) !== +0) {throw new Test262Error('bad');} else if (1/(-0 >>> 2) !== Number.NEGATIVE_INFINITY) {throw new Test262Error('bad');}" = some false := by kernel_rfl
example : accepts "if ((0 >>> 0) !== +0) {throw new Test262Error('bad');} else if (1/(-0) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = some false := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');} else {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');} else if (false) {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else ; if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} elseif (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else\nif(false) ; if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} ; else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw\nnew Test262Error('bad');} else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw /*\n*/ new Test262Error('bad');} else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad')}" = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else if (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');" = none := by kernel_rfl
example : accepts "if ((Number.NaN << 4) !== +0) {throw new Test262Error('bad');} else { if (1/(Number.NaN << 4) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');} " = none := by kernel_rfl
example : accepts "if ((Number('bad') >>> 9) !== +0) {throw new Test262Error('bad');} else if /* (1/(-0 >>> 3) !== Number.POSITIVE_INFINITY) {throw new Test262Error('bad');}" = none := by kernel_rfl
end JsProof.Test262.BinaryScript.ElseIf
open JsProof.Test262.BinaryScript
#print axioms JsProof.Test262.BinaryScript.Read.conditional
#print axioms JsProof.Test262.BinaryScript.ElseIf.pair_iff
#print axioms JsProof.Test262.BinaryScript.ElseIf.unsigned_zero
#print axioms JsProof.Test262.BinaryScript.ElseIf.exceptional
#print axioms JsProof.Test262.BinaryScript.ElseIf.accepts
