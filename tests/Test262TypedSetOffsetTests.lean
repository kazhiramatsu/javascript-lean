import Test262Reflexivity
import Test262TypedSetOffset

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSetOffset.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def inlineSource := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nsample=new TA(makeCtorArg([7,8]));\nsample.set([12],-0.5);\nassert(compareArray(sample,[12,8]),\"checked\");\n\nsample=new TA(makeCtorArg([8,7]));\nsample.set([12],{toString:function(){return 1;}});\nassert(compareArray(sample,[8,12]),\"checked\");\n},null,null,[\"immutable\"]);"
example : accepts inlineSource = true := by kernel_rfl
def typedSource := "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nvar src=new TA(makeCtorArg([7n]));\nsample=new TA(makeCtorArg([3n,5n]));\nsample.set(src,[1]);\nassert(compareArray(sample,[3n,7n]),\"checked\");\n\nsample=new TA(makeCtorArg([8n,9n]));\nsample.set(src,0.9);\nassert(compareArray(sample,[7n,9n]),\"checked\");\n},null,null,[\"immutable\"]);"
example : accepts typedSource = true := by kernel_rfl
def keptSource := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar src=[8,9];\nvar srcObj={length:2,'0':3,'1':9};\nvar sample,result;\nsample=new TA(makeCtorArg([1,2,2,3]));\nresult=sample.set(srcObj,2);\nassert(compareArray(sample,[1,2,3,9]),\"checked\" + sample);\nassert.sameValue(result,undefined,\"done\");\n\nsample=new TA(makeCtorArg([1,2,2,3]));\nresult=sample.set(src,1);\nassert(compareArray(sample,[1,8,9,3]),\"checked\" + sample);\nassert.sameValue(result,undefined,\"done\");\n},null,null,[\"immutable\"]);"
example : accepts keptSource = true := by kernel_rfl
example : accepts "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar sample;\nvar src=new TA(makeCtorArg([7n]));\nsample=new TA(makeCtorArg([3n,5n]));\nsample.set(src,[1]);\nassert(compareArray(sample,[7n,3n]),\"checked\");\n\nsample=new TA(makeCtorArg([8n,9n]));\nsample.set(src,0.9);\nassert(compareArray(sample,[7n,9n]),\"checked\");\n},null,null,[\"immutable\"]);" = false := by kernel_rfl
example : (Arg.plain none none).index = some 0 := by kernel_rfl
example : (Arg.scalar (.text [])).index = some 0 := by kernel_rfl
example : (Arg.array (some false)).index = some 0 := by kernel_rfl
example : (Arg.plain (some (.number (.ofNat 2))) (some (.text []))).index = some 2 := by kernel_rfl
#print axioms JsProof.Test262.TypedSetOffset.converted
#print axioms JsProof.Test262.TypedSetOffset.converted_number
#print axioms JsProof.Test262.TypedSetOffset.same_copy
#print axioms JsProof.Test262.TypedSetOffset.ordinary_run
#print axioms JsProof.Test262.TypedSetOffset.transfer
#print axioms JsProof.Test262.TypedSetOffset.verified
#print axioms JsProof.Test262.TypedSetOffset.Staged.passBoth
end JsProof.Test262.TypedSetOffset.Checks
