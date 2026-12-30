import ObjectIntlLocaleTrapsGet
import ObjectArrayLogAppend

/-!
Realize the callback-key projection as the ordered push operations on
an ordinary Array. The log Array is disjoint from the proxy and cannot
be observed between pushes. Only its own state changes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleTraps
open Values (Text)
open Canonical.Effect (Memory)
open ArrayCallback.Dense (base buffer)
open Assign (indexKey lengthKey)
open Locales (text)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000

def put (m : Method) (xs : List Value) : Memory :=
  ((memory m (path m)).allocate (buffer (some 1) xs)).2

inductive Appends (m : Method) : List Value → List Value → Memory → Prop where
  | done : Appends m xs [] (put m xs)
  | next :
    ArrayLog.Pushed (base Canonical.Effect.reject) (put m xs) 9 k (put m (xs ++ [text k])) →
    Appends m (xs ++ [text k]) rest h → Appends m xs (text k :: rest) h

theorem pushReads : Appends .read [] (output .read) (traceHeap .read) := by
  rw [getResults.order]
  exact .next (ArrayLog.pushed rfl) <| .next (ArrayLog.pushed rfl) <|
    .next (ArrayLog.pushed rfl) <| .next (ArrayLog.pushed rfl) <|
    .next (ArrayLog.pushed rfl) .done

theorem pushHas : Appends .has [] (output .has) (traceHeap .has) := by
  change Appends .has [] ([0,1,2,3,4,5,6,7].map fun i => keyValue (indexKey i)) _
  exact .next (ArrayLog.pushed rfl) <| .next (ArrayLog.pushed rfl) <|
    .next (ArrayLog.pushed rfl) <| .next (ArrayLog.pushed rfl) <|
    .next (ArrayLog.pushed rfl) <| .next (ArrayLog.pushed rfl) <|
    .next (ArrayLog.pushed rfl) <| .next (ArrayLog.pushed rfl) .done

end JsProof.Objects.Intl.LocaleTraps
