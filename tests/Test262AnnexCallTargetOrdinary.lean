import Test262AnnexCallTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexCallTarget.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexCallTarget.lexAll s | none
  let c ← AnnexCallTarget.parse ts
  return AnnexCallTarget.check c

theorem update : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){f()++;});assert(!fValueOfCalled);assert(fCalled);"# = some true := by kernel_rfl
theorem compound : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}var gCalled=false;function g(){gCalled=true;return 1;}assert.throws(ReferenceError,function(){f()+=g();});assert(!fValueOfCalled);assert(fCalled);assert(!gCalled);"# = some true := by kernel_rfl
theorem store : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}var gCalled=false;function g(){gCalled=true;return 1;}assert.throws(ReferenceError,function(){f()=g();});assert(!gCalled);assert(!fValueOfCalled);assert(fCalled);"# = some true := by kernel_rfl
theorem loop_index : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){for(f() in [1]){}});assert(!fValueOfCalled);assert(fCalled);"# = some true := by kernel_rfl
theorem loop_value : checked r#"var fCalled=false;var fValueOfCalled=false;function f(){fCalled=true;return {valueOf(){fValueOfCalled=true;return 1;}};}assert.throws(ReferenceError,function(){for(f() of [1]){}});assert(!fValueOfCalled);assert(fCalled);"# = some true := by kernel_rfl
theorem acts : checked r#"function async(){}assert.throws(ReferenceError,function(){++async();});assert.throws(ReferenceError,function(){async()=1;});assert.throws(ReferenceError,function(){for(async() of [1]){}});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexCallTarget.Ordinary.update
#print axioms JsProof.Test262.AnnexCallTarget.Ordinary.compound
#print axioms JsProof.Test262.AnnexCallTarget.Ordinary.store
#print axioms JsProof.Test262.AnnexCallTarget.Ordinary.loop_index
#print axioms JsProof.Test262.AnnexCallTarget.Ordinary.loop_value
#print axioms JsProof.Test262.AnnexCallTarget.Ordinary.acts

end JsProof.Test262.AnnexCallTarget.Ordinary
