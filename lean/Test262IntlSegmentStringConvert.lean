import Test262IntlSegmentStringRealm
import Test262IntlSegmentStringRead

/-!
Execute the two different coercions per row. The template interpolates the whole arguments array, making null and undefined empty in the diagnostic but not in the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentString
open Values Objects


set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open GeneratorMeta (V str num flag ascii)
open IntlSegments (segmenterId segmentsProto slots)

def decimalValue := (NumericText.toNumber (ascii "1.23")).getD .nan
theorem decimal_read : NumericText.toNumber (ascii "1.23") = some decimalValue := by kernel_rfl

def Argument.args : Argument → List V
  | .omitted => []
  | .undef => [.undef]
  | .null => [.primitive .null]
  | .flag b => [GeneratorMeta.flag b]
  | .twelve => [num 12]
  | .decimal => [.primitive (.number decimalValue)]
  | .array => [.object 20]
  | .plain => [.object 19]

def Argument.input : Argument → Text
  | .omitted | .undef => ascii "undefined"
  | .null => ascii "null"
  | .flag b => ascii (if b then "true" else "false")
  | .twelve => ascii "12"
  | .decimal => ascii "1.23"
  | .array => ascii "a,b"
  | .plain => ascii "[object Object]"

def Argument.message : Argument → Text
  | .omitted | .undef | .null => []
  | x => x.input

def Argument.value (x : Argument) := x.args.headD .undef

def Argument.after (x : Argument) :=
  (Intl.Segments.make segmentsProto segmenterId x.input (scene x.args)).2.1

theorem as_input (x : Argument) :
    asInput (scene x.args) x.value = some (.normal x.input,scene x.args) := by
  cases x with
  | flag b => cases b <;> kernel_rfl
  | _ => kernel_rfl

theorem as_message (x : Argument) :
    asMessage x.after (.object 21) = some (.normal x.message,x.after) := by
  cases x with
  | flag b => cases b <;> kernel_rfl
  | _ => kernel_rfl

theorem joins (x : Argument) :
    ArrayJoin.invoke (join asInput) x.after (.object 21) .undef 2 =
      some (.normal x.message,x.after) := by
  cases x with
  | flag b => cases b <;> kernel_rfl
  | _ => kernel_rfl

structure Converted (x : Argument) : Prop where
  primitive : Strings.Coerced (ops primitive) (scene x.args) x.value .string codec.asText
    (.normal x.input,scene x.args)
  result :
    let (v,l,storage) := Intl.Segments.make segmentsProto segmenterId x.input (scene x.args)
    Intl.Segments.segment segmentsProto slots (.object segmenterId) x.value
      (scene x.args) asInput = some (.normal (v,storage),l) ∧
    Intl.Segments.brand storage v = some ⟨segmenterId,x.input⟩
  diagnostic : Strings.Coerced (ops asInput) x.after (.object 21) .string codec.asText
    (.normal x.message,x.after)
  combined : ∃ n, ArrayJoin.Executes (join asInput) x.after (.object 21) .undef
    (.normal x.message,x.after) n ∧ n ≤ 2

theorem converted (a : Argument) : Converted a := by
  have ok := as_input a
  have m := Intl.Segments.created segmentsProto (IntlSegments.createdHere a.input).initialized ok
  exact ⟨Strings.coerce_iff.mp ok,⟨m.1,m.2.2⟩,Strings.coerce_iff.mp (as_message a),
    ArrayJoin.invoke_iff.mp (joins a)⟩

end JsProof.Test262.IntlSegmentString
