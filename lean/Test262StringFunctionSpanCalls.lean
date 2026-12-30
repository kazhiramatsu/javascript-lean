import Test262StringFunctionSpanShape
import ObjectStringPositionLaws

/-! All three conversions use the same receiver-aware object machine.
The result is a UTF-16 string, and the trace fixes the order of the
receiver, start and end conversions. -/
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

def nilValue := Objects.Value.primitive .null
def num (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def Call (m : Segment) (s : Display) (v : Text) (i : ObjectId)
    (a b : Objects.Value) (t : Text) (x y : Number) (out : Text) :=
  Strings.Executes (ops m s v) (heap m) ((Strings.Position.span m).plan (.object i) [a,b])
    ⟨.normal (.text out),heap m,[.text (.object i) (.normal t),
      .number a (.normal x),.number b (.normal y)]⟩

theorem call_ok (seen : Strings.toText (ops m s v) (heap m) (.object i) =
      some (.normal t,heap m))
    (first : Strings.toNumber (ops m s v) (heap m) a = some (.normal x,heap m))
    (present : Strings.endArg [a,b] = some b)
    (last : Strings.toNumber (ops m s v) (heap m) b = some (.normal y,heap m))
    (result : out = m.answer t (ArraySearch.truncate x) (some (ArraySearch.truncate y))) :
    Call m s v i a b t x y out := by
  apply Strings.run_iff.mp
  exact (Strings.span_iff m (.object i) present).mpr
    ⟨rfl,t,_,x,_,y,seen,first,last,congrArg Datum.text result,rfl⟩

theorem substring (valid : Display.Valid s) (v : Text) :
    Call .substring s v fn nilValue (.object (generated .substring)) s.declaredText
      .posZero .nan [] :=
  call_ok (toText (inherited s v).1 (Strings.allowed_iff.mpr valid.1)) rfl rfl
    (toNaN (inherited s v).2.1 (CallableNumeric.parenthesis (marked valid.2.2)))
    (empty s.declaredText).symm

end JsProof.Test262.StringFunctionSpan
