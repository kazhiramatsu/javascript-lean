import Test262AnnexCallTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexCallTarget.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexCallTarget.lexAll s | none
  let c ← AnnexCallTarget.parse ts
  return AnnexCallTarget.check c

theorem missing_left : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){++f();});assert(!fCalled);"# = some false := by kernel_rfl
theorem converted : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){f()++;});assert(fValueOfCalled);"# = some false := by kernel_rfl
theorem reached_rhs : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}var gCalled=false;function g(){gCalled=true;return 1;}assert.throws(ReferenceError,function(){f()=g();});assert(gCalled);"# = some false := by kernel_rfl
theorem incorrect_class : checked r#"function async(){}assert.throws(TypeError,function(){async()+=1;});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexCallTarget.Wrong.missing_left
#print axioms JsProof.Test262.AnnexCallTarget.Wrong.converted
#print axioms JsProof.Test262.AnnexCallTarget.Wrong.reached_rhs
#print axioms JsProof.Test262.AnnexCallTarget.Wrong.incorrect_class

end JsProof.Test262.AnnexCallTarget.Wrong
