import Test262SmTypedSetGate
import ObjectTypedNatSchedule

/-! Live views and numeric cells used by both sorting and iterator proofs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262
open Objects
open Objects.TypedArrays (Element)

namespace SmTypedSeries
open Objects.TypedArrays.NatSort (datum)
open SmTypedSet (config live)

def view (e : Element) (n : Nat) := (config e n).record (live e n)
def cell := datum false

end SmTypedSeries

end JsProof.Test262
