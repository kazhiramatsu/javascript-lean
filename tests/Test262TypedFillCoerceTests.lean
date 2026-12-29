import Test262Reflexivity
import Test262TypedFillCoerce

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedFillCoerce.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def numericSource := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nsample=new TA(makeCtorArg([8]));\nsample.fill({toString:function(){return \"0\";},valueOf:function(){return 2;}});\nassert.sameValue(sample[0],2,\"precedence\");\n},null,null,['immutable']);"
example : accepts numericSource = true := by kernel_rfl
def bigSource := "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nsample=new TA(makeCtorArg([8n]));\nsample.fill({toString:function(){return \"9\";}});\nassert.sameValue(sample[0],9n,\"read\");\n},null,null,['immutable']);"
example : accepts bigSource = true := by kernel_rfl
def badSource := "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nsample=new TA(makeCtorArg([1n]));\nassert.throws(SyntaxError,function(){sample.fill(\"1.0\");},\"decimal\");\nassert.throws(TypeError,function(){sample.fill(5);},\"number\");\n},null,null,['immutable']);"
example : accepts badSource = true := by kernel_rfl
example : accepts "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nsample=new TA(makeCtorArg([1n]));\nassert.throws(TypeError,function(){sample.fill(\"1.0\");},\"decimal\");\nassert.throws(TypeError,function(){sample.fill(5);},\"number\");\n},null,null,['immutable']);" = false := by kernel_rfl
example : accepts "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nsample=new TA(makeCtorArg([8]));\nsample.fill({toString:function(){return \"0\";},valueOf:function(){return 2;}});\nassert.sameValue(sample[0],0,\"precedence\");\n},null,null,['immutable']);" = false := by kernel_rfl
example : cast .big .null = some .wrongType := by kernel_rfl
example : cast .big .undef = some .wrongType := by kernel_rfl
#print axioms JsProof.Test262.TypedFillCoerce.syntax_fresh
#print axioms JsProof.Test262.TypedFillCoerce.invalid_iff
#print axioms JsProof.Test262.TypedFillCoerce.actualBigInt
#print axioms JsProof.Test262.TypedFillCoerce.opened
#print axioms JsProof.Test262.TypedFillCoerce.observed
#print axioms JsProof.Test262.TypedFillCoerce.passBoth
end JsProof.Test262.TypedFillCoerce.Checks
