import Test262SmTypedClonePoison

/-!
A throwing own getter and a built-in buffer accessor share this call
handler. Length shadows can use the same receiver check and allocation
without loading any comparison or sorting model.
-/

set_option Elab.async false
namespace JsProof.Test262.SmTypedPoisonBuffer
open Objects
open Values (Text)
open TypedArrayStates (target bufferId)

def trap (message : Text) : Calls Unit := fun i v args h =>
  if i = 5 ∧ v = target ∧ args = [] then
    let (j,u) := h.allocate (SmTypedClone.thrown message)
    (.throwValue (.object j),u)
  else if i = 37 ∧ v = target ∧ args = [] then
    (.normal (.object bufferId),h)
  else (.typeError,h)

end JsProof.Test262.SmTypedPoisonBuffer
