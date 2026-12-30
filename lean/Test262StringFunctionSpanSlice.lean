import Test262StringFunctionSpanCalls

/-! Evaluate the nested call and its length before converting the
outer receiver. A numeric NaN start becomes zero. The displayed
generated function always has at least eight UTF-16 code units. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringFunctionSpan
open Objects
open Objects.Strings (Segment)
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open BoxedBrand (link)
open StringReplaceConstruct (functionBinding functionPrototypeBinding)

set_option exponentiation.threshold 4096

def Inner (s : Display) (v : Text) (n : Nat) :=
  let piece := take s.generatedText n
  Callee .slice (heap .slice) (generated .slice) ∧
    Call .slice s v (generated .slice) (.object fn) (num n) s.generatedText .nan
      (.ofNat n) piece ∧ Text.Representable piece ∧ piece.length = n

theorem inner (valid : Display.Valid s) (nan : CallableNumeric.extended v = some .nan)
    (width : n ≤ 8) : Inner s v n := by
  refine ⟨inner_selected,?_,Segment.representable _ valid.2.1 _ _,
    size _ (Nat.le_trans width (long valid.2.2))⟩
  refine call_ok (toText (inherited s v).2.2 (Strings.allowed_iff.mpr valid.2.1))
    (toNaN (from_value s v).1 nan) rfl rfl ?_
  rw [ArraySearch.trunc_nat (Nat.le_trans width (by decide))]
  rfl

def Nested (s : Display) (v : Text) (n : Nat) (out : Text) :=
  Inner s v n ∧ Call .slice s v fn nilValue (num (take s.generatedText n).length) v
    .posZero (.ofNat n) out

theorem nested (valid : Display.Valid s) (allowed : Strings.allowed v = true)
    (nan : CallableNumeric.extended v = some .nan) (width : n ≤ 8) :
    Nested s v n (take v n) := by
  have result := inner valid nan width
  refine ⟨result,?_⟩
  rw [result.2.2.2]
  refine call_ok (toText (from_value s v).2 allowed) rfl rfl rfl ?_
  rw [ArraySearch.trunc_nat (Nat.le_trans width (by decide))]
  rfl

end JsProof.Test262.StringFunctionSpan
