import Test262NumericText
import ValueDomain

/-!
The supported numeric conversions occur in both atomic stores and
wait-list operations. Neither a store expression nor its control
assignment is needed to interpret an index or timeout.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AtomicStoreViews
open Values (Datum Number)

def toNumber : Datum → Option Number
  | .number x => some x
  | .text s => NumericText.toNumber s
  | .undef => some .nan
  | _ => none

end JsProof.Test262.AtomicStoreViews
