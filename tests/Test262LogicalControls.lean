import Test262Arguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentScripts.LogicalControls

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem branch_ok : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1], 0); })(0, 1);"# = some true := by kernel_rfl

theorem branch_changed : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1], 1); })(0, 1);"# = some false := by kernel_rfl

theorem skip_throw_ok : checked .strict false r#"(function(a) { assert.sameValue(a && arguments.callee, false); })(false);"# = some true := by kernel_rfl

theorem skip_throw_changed : checked .strict false r#"(function(a) { assert.sameValue(a && arguments.callee, true); })(false);"# = some false := by kernel_rfl

theorem second_ok : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1], 6); })(4, 6);"# = some true := by kernel_rfl

theorem second_changed : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1], 4); })(4, 6);"# = some false := by kernel_rfl

theorem chain_ok : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1] && arguments[2], 6); })(1, true, 6);"# = some true := by kernel_rfl

theorem chain_changed : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1] && arguments[2], 1); })(1, true, 6);"# = some false := by kernel_rfl

theorem first_null_ok : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1], null); })(null, 3);"# = some true := by kernel_rfl

theorem first_null_changed : checked .both false r#"(function(a) { assert.sameValue(a && arguments[1], false); })(null, 3);"# = some false := by kernel_rfl

theorem strict_param_ok : checked .strict false r#"function f(a) { arguments[0] = 3; return a === 1 && arguments[0] === 3; } assert(f(1));"# = some true := by kernel_rfl

theorem strict_param_changed : checked .strict false r#"function f(a) { arguments[0] = 3; return a === 3 && arguments[0] === 3; } assert(f(1));"# = some false := by kernel_rfl

theorem sloppy_param_ok : checked .sloppy false r#"function f(a) { arguments[0] = 3; return a === 3 && arguments[0] === 3; } assert(f(1));"# = some true := by kernel_rfl

theorem sloppy_param_changed : checked .sloppy false r#"function f(a) { arguments[0] = 3; return a === 1 && arguments[0] === 3; } assert(f(1));"# = some false := by kernel_rfl

theorem branch_return_ok : checked .both false r#"function f(a) { if (a === 3 && arguments[1]) return true; } assert(f(3, 2));"# = some true := by kernel_rfl

theorem branch_return_changed : checked .both false r#"function f(a) { if (a === 2 && arguments[1]) return true; } assert(f(3, 2));"# = some false := by kernel_rfl

theorem non_boolean_ok : checked .both false r#"function f(a) { return a && arguments[1]; } assert(f(1, true));"# = some true := by kernel_rfl

theorem non_boolean_changed : checked .both false r#"function f(a) { return a && arguments[1]; } assert(f(1, 1));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.branch_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.branch_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.skip_throw_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.skip_throw_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.second_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.second_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.chain_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.chain_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.first_null_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.first_null_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.strict_param_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.strict_param_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.sloppy_param_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.sloppy_param_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.branch_return_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.branch_return_changed
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.non_boolean_ok
#print axioms JsProof.Test262.ArgumentScripts.LogicalControls.non_boolean_changed

end JsProof.Test262.ArgumentScripts.LogicalControls
