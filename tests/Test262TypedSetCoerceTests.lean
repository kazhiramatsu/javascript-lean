import Test262Reflexivity
import Test262TypedSetCoerce

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSetCoerce.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def numSource := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar obj1={valueOf:function(){return 3;}};\nvar obj2={toString:function(){return \"1\";}};\nvar arr=[obj1,obj2,[],[1]];\nvar sample=new TA(arr.length);\nvar expected=new TA(makeCtorArg([3,1,0,1]));\nsample.set(arr);\nassert(compareArray(sample,expected),\"sample: [\"+sample+\"], expected: [\"+expected+\"]\");\n},null,null,[\"immutable\"]);"
example : accepts numSource = true := by kernel_rfl

def bigSource := "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar obj1={valueOf:function(){return 3n;}};\nvar obj2={toString:function(){return \"1\";}};\nvar arr=[obj1,obj2,[],[1]];\nvar sample=new TA(arr.length);\nvar expected=new TA(makeCtorArg([3n,1n,0n,1n]));\nsample.set(arr);\nassert(compareArray(sample,expected),\"sample: [\"+sample+\"], expected: [\"+expected+\"]\");\n},null,null,[\"immutable\"]);"
example : accepts bigSource = true := by kernel_rfl

def swapSource := "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar obj1={valueOf:function(){return 3n;}};\nvar obj2={toString:function(){return \"1\";}};\nvar arr=[obj2,obj1,[],[1]];\nvar sample=new TA(arr.length);\nvar expected=new TA(makeCtorArg([3n,1n,0n,1n]));\nsample.set(arr);\nassert(compareArray(sample,expected),\"sample: [\"+sample+\"], expected: [\"+expected+\"]\");\n},null,null,[\"immutable\"]);"
example : accepts swapSource = false := by kernel_rfl

def wrongSource := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar obj1={valueOf:function(){return 3;}};\nvar obj2={toString:function(){return \"1\";}};\nvar arr=[obj1,obj2,[],[1]];\nvar sample=new TA(arr.length);\nvar expected=new TA(makeCtorArg([3,1,1,1]));\nsample.set(arr);\nassert(compareArray(sample,expected),\"sample: [\"+sample+\"], expected: [\"+expected+\"]\");\n},null,null,[\"immutable\"]);"
example : accepts wrongSource = false := by kernel_rfl

def unkSource := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar obj1={valueOf:function(){return 3;}};\nvar obj2={toString:function(){return \"1\";}};\nvar arr=[obj1,other,[],[1]];\nvar sample=new TA(arr.length);\nvar expected=new TA(makeCtorArg([3,1,0,1]));\nsample.set(arr);\nassert(compareArray(sample,expected),\"sample: [\"+sample+\"], expected: [\"+expected+\"]\");\n},null,null,[\"immutable\"]);"
example : accepts unkSource = false := by kernel_rfl

def shadowSource := "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\nvar obj1={valueOf:function(){return 3;}};\nvar obj2={toString:function(){return \"1\";}};\nvar arr=[obj1,obj2,[],[1]];\nvar sample=new TA(arr.length);\nvar expected=new TA(makeCtorArg([3n,1n,0n,1n]));\nsample.set(arr);\nassert(compareArray(sample,expected),\"sample: [\"+sample+\"], expected: [\"+expected+\"]\");\n},null,null,[\"immutable\"]);"
example : accepts shadowSource = false := by kernel_rfl

#print axioms JsProof.Test262.TypedSetCoerce.passBoth
#print axioms JsProof.Test262.TypedSetCoerce.arrays
end JsProof.Test262.TypedSetCoerce.Checks
