import Test262AnnexCallTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexCallTarget.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexCallTarget.lexAll s | return false
  return (AnnexCallTarget.parse ts).isSome

theorem excluded_unsupported_rhs : admitted r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){f()=g();});assert(!fValueOfCalled);assert(fCalled);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){++f();});assert(!fValueOfCalled);assert(fCalled);f();"# = false := by kernel_rfl
theorem excluded_return_lf : admitted r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return
{valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){++f();});assert(!fValueOfCalled);assert(fCalled);"# = false := by kernel_rfl
theorem excluded_postfix_lf : admitted r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){f()/*
*/++;});assert(!fValueOfCalled);assert(fCalled);"# = false := by kernel_rfl
theorem excluded_empty_loop : admitted r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){for(f() of []){}});assert(!fValueOfCalled);assert(fCalled);"# = false := by kernel_rfl
theorem excluded_early : admitted r#""use strict";var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){++f();});assert(!fValueOfCalled);assert(fCalled);"# = false := by kernel_rfl
theorem excluded_logical : admitted r#"function async(){}assert.throws(ReferenceError,function(){async()&&=1;});"# = false := by kernel_rfl
theorem excluded_bad_flag : admitted r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){++f();});assert(gCalled);"# = false := by kernel_rfl
theorem excluded_wrong_callee : admitted r#"function async(){}assert.throws(ReferenceError,function(){other()=1;});"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"function async(){}assert.throws(ReferenceError,function(){async()=>42;});"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_unsupported_rhs
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_extra
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_return_lf
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_postfix_lf
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_empty_loop
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_early
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_logical
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_bad_flag
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_wrong_callee
#print axioms JsProof.Test262.AnnexCallTarget.Boundary.excluded_arrow

end JsProof.Test262.AnnexCallTarget.Boundary
