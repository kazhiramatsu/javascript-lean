import Test262Reflexivity
import Test262ArraySignedStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySigned.Checks
open Objects Values



def check (pieces : List String) : Bool :=
  ((pieces.mapM readPiece).bind grouped).any verify


example : check ["var obj={};obj.pop=Array.prototype.pop;",
  "obj.length=Infinity;var pop=obj.pop();if(pop!==undefined){throw new Test262Error('missing'+(pop));}if(obj.length!==9007199254740990){throw new Test262Error('cap'+(obj.length));}"] =
  true := by kernel_rfl
example : check ["var obj={};obj.shift=Array.prototype.shift;",
  "obj.length=-0;var shift=obj.shift();if(shift!==undefined){throw new Test262Error('empty'+(shift));}if(obj.length!==0){throw new Test262Error('zero'+(obj.length));}else{if(1/obj.length!==Infinity){throw new Test262Error('sign'+(obj.length));}}"] =
  true := by kernel_rfl
example : check ["var obj={};obj.join=Array.prototype.join;",
  "var x = new Number(0);obj.length=x;if(obj.join()!==''){throw new Test262Error('observed'+(obj.join()));}if(obj.length!==x){throw new Test262Error('alias'+(obj.length));}"] =
  true := by kernel_rfl
example : check ["var obj={};obj.join=Array.prototype.join;",
  "obj.length=-0;if(obj.join()!==''){throw new Test262Error('observed'+(obj.join()));}if(obj.length!==0){throw new Test262Error('zero'+(obj.length));}else{if(1/obj.length!==Infinity){throw new Test262Error('sign'+(obj.length));}}"] =
  false := by kernel_rfl
example : check ["var obj={};obj.join=Array.prototype.join;",
  "obj.length=NaN;if(obj.join()!==''){throw new Test262Error('observed'+(obj.join()));}if(obj.length!==NaN){throw new Test262Error('fail'+(obj.length));}"] =
  false := by kernel_rfl
example : check ["var obj={};obj.shift=Array.prototype.shift;",
  "obj.length=0.5;var shift=obj.shift();if(shift!==undefined){throw new Test262Error('wrong'+(shift));}if(obj.length!==0.5){throw new Test262Error('wrong'+(obj.length));}"] =
  false := by kernel_rfl

#print axioms JsProof.Test262.ArraySigned.inherited
#print axioms JsProof.Test262.ArraySigned.wrapped
#print axioms JsProof.Test262.ArraySigned.zero_sign
#print axioms JsProof.Test262.ArraySigned.nan_distinction
#print axioms JsProof.Test262.ArraySigned.sound
#print axioms JsProof.Test262.ArraySigned.Staged.passBoth

end JsProof.Test262.ArraySigned.Checks
