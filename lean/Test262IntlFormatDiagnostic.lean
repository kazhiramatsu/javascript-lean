import ObjectIntlFormatRequest
import Test262JSONWriteHeap
import Test262Reflexivity

/-!
The eager assertion diagnostic never attempts to serialize a BigInt.
Run JSON.stringify on the data-only options record in insertion order,
or convert undefined directly. The live options object is preserved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFormat
open Values Objects


open Intl.Format (Money Choice)
open Intl.Options (ascii)
open GeneratorMeta (Store)
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

def printed : Choice → Text
  | .omitted => ascii "undefined"
  | .percent => ascii "{\"style\":\"percent\"}"
  | .currency c => ascii ("{\"style\":\"currency\",\"currency\":\"" ++ c.name ++
      "\",\"currencyDisplay\":\"symbol\"}")
  | .fixed => ascii ("{\"useGrouping\":false,\"minimumIntegerDigits\":3," ++
      "\"minimumFractionDigits\":1,\"maximumFractionDigits\":3}")

def image (q : Choice) : Store := ⟨[{},{prototype:=some 0},q.bag],()⟩
def JSON (q : Choice) := JSONWrite.Starts (JSONWriteHeap.world (S:=Unit) (image q))
  8 {} 0 (image q) (.object 2)
  (.normal (some (printed q)),((image q).allocate (Reviver.root 0 (.object 2))).2)

theorem percent : JSON .percent := JSONWrite.start_iff.mp (by kernel_rfl)
theorem currency (c : Money) : JSON (.currency c) := by
  cases c <;> exact JSONWrite.start_iff.mp (by kernel_rfl)
theorem disabled : JSON .fixed := JSONWrite.start_iff.mp (by kernel_rfl)

theorem message (q : Choice) :
    (q = .omitted ∧ printed q = ascii "undefined") ∨ JSON q := by
  cases q with
  | omitted => exact .inl ⟨rfl,rfl⟩
  | currency c => exact .inr (currency c)
  | fixed => exact .inr disabled
  | percent => exact .inr percent
end JsProof.Test262.IntlFormat
