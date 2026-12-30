import Test262StringFrameCalls
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringFrameCalls.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringFrameCalls.lexAll s | return false
  return (StringFrameCalls.parse ts).isSome

theorem excluded_unresolved : admitted r#"function read(){assert.sameValue('x'.at(0),'x');} missing();"# = false := by kernel_rfl
theorem excluded_unused : admitted r#"function read(){assert.sameValue('x'.at(0),'x');} function write(){assert.sameValue('q'.at(0),'q');} read();"# = false := by kernel_rfl
theorem excluded_use_before_init : admitted r#"function f(){assert.sameValue(String.prototype.at.call(v,0),'x');var v='x';} f();"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function f(){assert.sameValue('k'.at(0),'k');var String=12;} f();"# = false := by kernel_rfl
theorem excluded_global_name : admitted r#"function assert(){assert.sameValue('k'.at(0),'k');} assert();"# = false := by kernel_rfl
theorem excluded_redeclare : admitted r#"function f(){assert.sameValue('k'.at(0),'k');} function f(){assert.sameValue('l'.at(0),'l');} f();"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"function f(){assert.sameValue('k'.at(0),'k');} f(); undefined;"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"function f(){var y={toString(){return 'k';}};assert.sameValue(String.prototype.at.call(y,0),'k');} f();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_unresolved
#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_unused
#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_use_before_init
#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_global_name
#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_redeclare
#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringFrameCalls.Boundary.excluded_escape

end JsProof.Test262.StringFrameCalls.Boundary
