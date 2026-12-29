import Test262Reflexivity
import Test262TypedSortGate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortGate.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def inplaceSource := "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample = new TA(makeCtorArg([7n,8n]));\nassert.throws(TypeError,function(){sample.sort(/a/g);});\nassert.throws(TypeError,function(){sample.sort(false);});\n}, null,null,['immutable']);"
example : accepts inplaceSource = true := by kernel_rfl
def copiedSource := "var invalidComparators=[true,/a/g,[],{},2n,Symbol()];\ntestWithTypedArrayConstructors((TA,makeCtorArg)=>{\nconst ta=new TA(makeCtorArg([7,8]));\nfor(var i=0;i<invalidComparators.length;i++){\nassert.throws(TypeError,function(){ta.toSorted(invalidComparators[i]);},String(invalidComparators[i]));\n}\n});"
example : accepts copiedSource = true := by kernel_rfl
def caughtSource := "testWithTypedArrayConstructors((TA,makeCtorArg)=>{\nvar calls=0;var ta=new TA(makeCtorArg([9,7,8]));\ntry{ta.toSorted(()=>{++calls;if(calls===1){throw new Test262Error();}});}catch(e){}\nassert.sameValue(calls<=1,true,\"once\");\n});"
example : accepts caughtSource = true := by kernel_rfl
example : accepts "var invalidComparators=[true,/a/g,[],{},undefined,Symbol()];\ntestWithTypedArrayConstructors((TA,makeCtorArg)=>{\nconst ta=new TA(makeCtorArg([7,8]));\nfor(var i=0;i<invalidComparators.length;i++){\nassert.throws(TypeError,function(){ta.toSorted(invalidComparators[i]);},String(invalidComparators[i]));\n}\n});" = false := by kernel_rfl
example : accepts "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample = new TA(makeCtorArg([7n,8n]));\nassert.throws(TypeError,function(){sample.sort(/a/g);});\nassert.throws(TypeError,function(){sample.sort(function(){});});\n}, null,null,['immutable']);" = false := by kernel_rfl
example : accepts "testWithTypedArrayConstructors((TA,makeCtorArg)=>{\nvar calls=0;var ta=new TA(makeCtorArg([9,7,8]));\ntry{ta.toSorted(()=>{++calls;if(calls===1){throw new Test262Error();}});}catch(e){}\nassert.sameValue(calls<=0,true,\"once\");\n});" = false := by kernel_rfl
example : (lexAll "(TA,makeCtorArg)\n=>{}").toOption.isNone = true := by kernel_rfl
#print axioms JsProof.Objects.TypedArrays.Order.Abort.saved
#print axioms JsProof.Objects.TypedArrays.Order.Abort.no_more
#print axioms JsProof.Objects.TypedArrays.Order.Abort.nonempty_iff
#print axioms JsProof.Test262.TypedSortGate.zero_bad
#print axioms JsProof.Test262.TypedSortGate.cannot_mask
#print axioms JsProof.Test262.TypedSortGate.passBoth
end JsProof.Test262.TypedSortGate.Checks
