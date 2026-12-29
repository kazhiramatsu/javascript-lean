import Test262Reflexivity
import Test262TypedSortCalls

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortCalls.Checks
open Objects Values



def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false


def saved := "var expectedThis=(function(){return this;})();\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){\n var sample=new TA(makeCtorArg([3n,3n]));\n var calls=[];\n var comparefn=function(){calls.push([this,arguments]);};\n sample.sort(comparefn);\n assert(calls.length>0);\n calls.forEach(function(args){\n   assert.sameValue(args[0],expectedThis);assert.sameValue(args[1].length,2);\n   assert.sameValue(args[1][0],3n);assert.sameValue(args[1][1],3n);\n });\n},null,null,[\"immutable\"]);"
def stopped := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\n var sample=new TA(makeCtorArg([2,8]));var calls=0;\n var comparefn=function(){calls+=1;throw new Test262Error();};\n assert.throws(Test262Error,function(){sample.sort(comparefn);});\n assert.sameValue(calls,1);\n},null,null,[\"immutable\"]);"
example : accepts saved = true := by kernel_rfl
example : accepts stopped = true := by kernel_rfl
example : verify ⟨.numeric,[.number (.ofNat 2)],.save ⟨0,.number (.ofNat 2)⟩
    ⟨2,.number (.ofNat 2)⟩⟩ = false := by kernel_rfl
example : verify ⟨.big,[.big 1,.big 2],.stop 2⟩ = false := by kernel_rfl
example : verify ⟨.big,[.big 1,.big 2],.save ⟨0,.big 1⟩ ⟨0,.big 1⟩⟩ = false := by kernel_rfl
example (strict : Bool) : ¬ Checked (.stop 1) strict [] := fails_empty _ _
example (q qs) : Checked (.stop 1) true (q::qs) :=
  ⟨increment,q,qs,rfl,rfl⟩
example : thisValue false = .object TypedCallback.globalId := rfl
example : thisValue true = .undef := rfl

#print axioms JsProof.Test262.TypedSortCalls.possible
#print axioms JsProof.Test262.TypedSortCalls.fails_empty
#print axioms JsProof.Test262.TypedSortCalls.checks
#print axioms JsProof.Test262.TypedSortCalls.run
#print axioms JsProof.Test262.TypedSortCalls.passBoth
end JsProof.Test262.TypedSortCalls.Checks
