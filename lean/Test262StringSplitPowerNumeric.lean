import ObjectCompoundPower
import Test262CompoundNumbers
import Test262StringSplitOrder

/-! ECMA-262 §6.1.6.1.3, step 13. The engine's exact result at a
specific operand pair is an explicit premise. All three mathematical
naturals are separately checked for exact binary64 representation.
Any following arithmetic uses the ordinary rounded Number operator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open JsProof.Test262.Compound.ArithmeticNumber (sum)

inductive Adjust where
  | unchanged | plusOne | minusOne | negPlusOne
  deriving Lean.ToExpr

def adjust (x : Number) : Adjust → Option Number
  | .unchanged => some x
  | .plusOne => sum x (.ofNat 1)
  | .minusOne => sum x (Number.ofNat 1).negate
  | .negPlusOne => sum x.negate (.ofNat 1)

structure Power where
  exponent : Nat
  tail : Adjust
  deriving Lean.ToExpr

def Power.compute (p : Power) : Option Number := do
  guard (decide (p.exponent ≤ 53))
  guard (decide (2^p.exponent ≤ 2^53))
  adjust (.ofNat (2^p.exponent)) p.tail

def Power.ValueAt (p : Power) (engine : Engine) (result : Number) :=
  Inputs 2 p.exponent ∧ adjust (engine (.ofNat 2) (.ofNat p.exponent)) p.tail = some result

theorem Power.safe {p : Power} (ok : p.compute = some result) : Inputs 2 p.exponent := by
  obtain ⟨_,e,hit⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,r,_⟩ := Assign.bind_some_iff.mp hit
  exact ⟨Number.natural_exact (by decide),
    Number.natural_exact (Nat.le_trans (of_decide_eq_true (GeneratorMeta.guarded e)) (by decide)),
    Number.natural_exact (of_decide_eq_true (GeneratorMeta.guarded r))⟩

theorem Power.evaluated {p : Power} (ok : p.compute = some result)
    (expected : ExactAt engine 2 p.exponent) : p.ValueAt engine result := by
  refine ⟨safe ok,?_⟩
  unfold ExactAt at expected
  rw [expected]
  obtain ⟨_,_,hit⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,val⟩ := Assign.bind_some_iff.mp hit
  exact val

end JsProof.Test262.StringSplitPower
