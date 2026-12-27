import Test262ArgumentContext
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentContexts.Controls

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem strict_arguments_ok : checked .strict false r#"assert.throws(SyntaxError, function() { eval("arguments = 71;"); });"# = some true := by kernel_rfl

theorem strict_arguments_changed : checked .strict false r#"assert.throws(SyntaxError, function() { eval("v = 71;"); });"# = some false := by kernel_rfl

theorem strict_eval_ok : checked .strict false r#"assert.throws(SyntaxError, function() { eval("eval = 0"); });"# = some true := by kernel_rfl

theorem strict_eval_changed : checked .strict false r#"assert.throws(SyntaxError, function() { eval("ok = 0"); });"# = some false := by kernel_rfl

theorem nested_ok : checked .strict false r#"assert.throws(SyntaxError, function() { eval("(function inner(){ arguments = 1; }());"); });"# = some true := by kernel_rfl

theorem nested_changed : checked .strict false r#"assert.throws(SyntaxError, function() { eval("(function inner(){ val = 1; }());"); });"# = some false := by kernel_rfl

theorem caller_ok : checked .strict false r#"assert.throws(SyntaxError, function() { (function h() { eval("arguments = 3;"); })(34); });"# = some true := by kernel_rfl

theorem caller_changed : checked .strict false r#"assert.throws(SyntaxError, function() { (function h() { eval("z = 3;"); })(34); });"# = some false := by kernel_rfl

theorem value_ok : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "0", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "0", {value: 2, writable: true, enumerable: true});
assert.sameValue(log, "quiet");"# = some true := by kernel_rfl

theorem value_changed : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "0", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "0", {value: 4, writable: true, enumerable: true});
assert.sameValue(log, "quiet");"# = some false := by kernel_rfl

theorem assignment_ok : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "0", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "0", {value: 2, writable: true, configurable: true});
assert.sameValue(log, "quiet");"# = some true := by kernel_rfl

theorem assignment_changed : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "0", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "0", {value: 2, writable: true, configurable: true});
assert.sameValue(log, 2);"# = some false := by kernel_rfl

theorem length_ok : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "length", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "length", {value: 1, writable: true, configurable: true});
assert.sameValue(log, "quiet");"# = some true := by kernel_rfl

theorem length_changed : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "length", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "length", {value: 4, writable: true, configurable: true});
assert.sameValue(log, "quiet");"# = some false := by kernel_rfl

theorem hidden_ok : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "length", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })();
verifyProperty(a, "length", {value: 0, enumerable: false});
assert.sameValue(log, "quiet");"# = some true := by kernel_rfl

theorem hidden_changed : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "length", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })();
verifyProperty(a, "length", {value: 0, enumerable: true});
assert.sameValue(log, "quiet");"# = some false := by kernel_rfl

theorem callee_ok : checked .sloppy true r#"Object.defineProperty(Object.prototype, "callee", {value: 2, writable: false, configurable: true});
var a = (function() { return arguments; })();
assert.sameValue(typeof a.callee, "function");
verifyProperty(a,"callee",{writable: true});"# = some true := by kernel_rfl

theorem callee_changed : checked .sloppy true r#"Object.defineProperty(Object.prototype, "callee", {value: 2, writable: false, configurable: true});
var a = (function() { return arguments; })();
assert.sameValue(typeof a.callee, "function");
verifyProperty(a,"callee",{writable: false});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentContexts.Controls.strict_arguments_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.strict_arguments_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.strict_eval_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.strict_eval_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.nested_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.nested_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.caller_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.caller_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.value_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.value_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.assignment_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.assignment_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.length_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.length_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.hidden_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.hidden_changed
#print axioms JsProof.Test262.ArgumentContexts.Controls.callee_ok
#print axioms JsProof.Test262.ArgumentContexts.Controls.callee_changed

end JsProof.Test262.ArgumentContexts.Controls
