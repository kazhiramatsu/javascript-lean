import ObjectIntlNumericAbruptRequest
import Test262JSONWriteHeap
import Test262Reflexivity

/-!
Both diagnostic arguments serialize the actual option literal before assert.throws can invoke its callback. A fresh root wrapper preserves the source object. In particular, -Infinity is emitted as JSON null, and ß survives unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumericAbrupt
open Values (Text)
open Options (ascii)
open JsProof.Test262
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 4096

def BadOption.json : BadOption → Text
  | .matcher => ascii "{\"localeMatcher\":null}"
  | .style => ascii "{\"style\":\"invalid\"}"
  | .missing => ascii "{\"style\":\"currency\"}"
  | .money => ascii "{\"style\":\"currency\",\"currency\":\"" ++ code ++ ascii "\"}"
  | .significant => ascii "{\"maximumSignificantDigits\":null}"
  | .usage => ascii "{\"usage\":\"invalid\"}"
  | .sensitivity => ascii "{\"sensitivity\":\"invalid\"}"

namespace Message
def original (b : BadOption) : Heap Unit := ⟨[{},{},b.bag],()⟩
def output (b : BadOption) := ((original b).allocate (Reviver.root 0 (.object 2))).2

structure Serialized (b : BadOption) : Prop where
  start : JSONWrite.Starts (JSONWriteHeap.world (original b)) 2 {} 0 (original b) (.object 2)
    (.normal (some b.json),output b)
  unmodified : (output b).node 2 = some b.bag

theorem serialized (b) : Serialized b := by
  refine ⟨JSONWrite.start_iff.mp ?_,rfl⟩
  cases b <;> kernel_rfl
end Message

end JsProof.Objects.Intl.NumericAbrupt
