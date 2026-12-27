import Test262ArgumentProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentProbes.Controls2

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem replace_fn_ok : checked .sloppy false r#"var local = "new";
function f() { arguments.callee = local; return arguments; }
try { if (f().callee !== local) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem replace_fn_changed : checked .sloppy false r#"var local = "new";
function f() { arguments.callee = local; return arguments; }
try { if (f().callee !== "old") { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem constructor_ok : checked .both false r#"function f() { return arguments.constructor.prototype; }
try { if (f() !== Object.prototype) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem constructor_changed : checked .both false r#"function f() { return arguments.constructor.prototype; }
try { if (f() !== null) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem read_throws_ok : checked .strict false r#"assert.throws(TypeError, function() { arguments.callee; });"# = some true := by kernel_rfl

theorem read_throws_changed : checked .strict false r#"assert.throws(TypeError, function() { arguments.length; });"# = some false := by kernel_rfl

theorem write_throws_ok : checked .strict false r#"var x = function() { return arguments; }();
assert.throws(TypeError, function() { x.callee = {}; });"# = some true := by kernel_rfl

theorem write_throws_changed : checked .strict false r#"var x = function() { return arguments; }();
assert.throws(TypeError, function() { x.length = {}; });"# = some false := by kernel_rfl

theorem verify_hidden_ok : checked .both true r#"var x = function() { return arguments; }();
verifyProperty(x, "callee", {enumerable: false});"# = some true := by kernel_rfl

theorem verify_hidden_changed : checked .both true r#"var x = function() { return arguments; }();
verifyProperty(x, "callee", {enumerable: true});"# = some false := by kernel_rfl

theorem shadow_ok : checked .sloppy false r#"function h() { var arguments = undefined; (function (a,b) { assert.sameValue(arguments.length, 0); })(); } h();"# = some true := by kernel_rfl

theorem shadow_changed : checked .sloppy false r#"function h() { var arguments = undefined; (function (a,b) { assert.sameValue(arguments.length, 2); })(); } h();"# = some false := by kernel_rfl

theorem repeated_ok : checked .both false r#"function f() { return arguments.length; }
if (!(f(2) === 1)) { throw new Test262Error("one"); }
if (!(f() === 0)) { throw new Test262Error("next"); }"# = some true := by kernel_rfl

theorem repeated_changed : checked .both false r#"function f() { return arguments.length; }
if (!(f(2) === 1)) { throw new Test262Error("one"); }
if (!(f() === 1)) { throw new Test262Error("next"); }"# = some false := by kernel_rfl

theorem expression_ok : checked .both false r#"function f() { return arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }
var g = function() { return arguments.length; };
try { if (g(1) !== 1) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some true := by kernel_rfl

theorem expression_changed : checked .both false r#"function f() { return arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }
var g = function() { return arguments.length; };
try { if (g(1) !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentProbes.Controls2.replace_fn_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.replace_fn_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls2.constructor_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.constructor_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls2.read_throws_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.read_throws_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls2.write_throws_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.write_throws_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls2.verify_hidden_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.verify_hidden_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls2.shadow_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.shadow_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls2.repeated_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.repeated_changed
#print axioms JsProof.Test262.ArgumentProbes.Controls2.expression_ok
#print axioms JsProof.Test262.ArgumentProbes.Controls2.expression_changed

end JsProof.Test262.ArgumentProbes.Controls2
