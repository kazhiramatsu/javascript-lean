import ObjectCompoundPower
import Test262RegExpTemplateFactory
import Test262RegExpClosureValue
import Test262RegExpExecArguments

/-! Math.pow can be implementation-approximated at these operands.
State the engine hypothesis at just the two calls the reader found.
The input representations, the exact powers and the operations after
the calls are separate facts. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForcedIndex
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text Frame library)
open Compound.Power (Engine Inputs ExactAt represents)

def power (e : Nat) := Number.ofNat (2^e)

theorem represents_power {e : Nat} (size : e ≤ 54) : Inputs 2 e := by
  refine ⟨Number.natural_exact (by decide),Number.natural_exact
    (Nat.le_trans size (by decide)),?_⟩
  by_cases early : e ≤ 53
  · exact Number.natural_exact (Nat.pow_le_pow_right (by decide) early)
  · have : e = 54 := Nat.le_antisymm size (Nat.lt_of_not_ge early)
    cases this
    rfl

theorem clamped {z : Number}
    (excess : ArraySearch.toLength (ArraySearch.truncate z) = ArraySearch.limit)
    {subject : Text} (small : subject.length ≤ ArraySearch.limit) (unicode : Bool) :
    RegExpExec.index subject unicode z = power 53 := by
  rw [RegExpExec.index,excess,RegExpExec.past (Nat.le_succ_of_le small)]
  rfl

theorem boundary {engine : Engine}
    (left : ExactAt engine 2 54) (right : ExactAt engine 2 53)
    {subject : Text} (small : subject.length ≤ ArraySearch.limit) (unicode : Bool) :
    let raw := engine (.ofNat 2) (.ofNat 54)
    ArraySearch.truncate raw = .natural (2^54) ∧
    ArraySearch.toLength (ArraySearch.truncate raw) = 2^53-1 ∧
    RegExpExec.index subject unicode raw = engine (.ofNat 2) (.ofNat 53) := by
  unfold ExactAt at left right
  dsimp only
  rw [left,right]
  exact ⟨rfl,rfl,clamped rfl small unicode⟩

end JsProof.Test262.RegExpForcedIndex
