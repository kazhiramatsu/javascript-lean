import Test262Reflexivity
import Test262TypedChangePreserves

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedChangePreserves.Checks
open Objects Values


def run (tail : String) : Bool :=
  let src := "testWithTypedArrayConstructors((TA,makeCtorArg)=>{" ++
    "var ta=new TA(makeCtorArg([5,3]));ta.toReversed();" ++ tail ++ "});"
  match lexAll src with
  | .ok t => (parse t).any verify
  | .error _ => false

example : run "assert.compareArray(ta,[5,3]);assert.notSameValue(ta.with(1,3),ta);" = true :=
  by kernel_rfl
example : run "assert.compareArray(ta,[3,5]);assert.notSameValue(ta.toSorted(),ta);" = false :=
  by kernel_rfl
example : run "assert.compareArray(ta,[5,3]);assert.notSameValue(ta.with(2,3),ta);" = false :=
  by kernel_rfl
example : run "assert.compareArray(ta,[5,3]);assert.sameValue(ta.toSorted(),ta);" = false :=
  by kernel_rfl
example : run "assert.compareArray(ta,[5,3]);" = false := by kernel_rfl

private def sample := [Datum.number (.ofNat 3),.number (.ofNat 1)]
example : verify ⟨sample,.sort false,sample,[.reverse]⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.TypedChangePreserves.passBoth
#print axioms JsProof.Test262.TypedChangePreserves.serial
#print axioms JsProof.Objects.DataViews.Fresh.layout
end JsProof.Test262.TypedChangePreserves.Checks
