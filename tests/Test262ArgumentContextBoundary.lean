import Test262ArgumentContext
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentContexts.Boundary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem sloppy : checked .sloppy false r#"assert.throws(SyntaxError, function() { eval("arguments = 1;"); });"# = some false := by kernel_rfl

theorem indirect : checked .both false r#"assert.throws(SyntaxError, function() { (0,eval)("arguments = 1;"); });"# = none := by kernel_rfl

theorem not_syntax : checked .both false r#"assert.throws(ReferenceError, function() { eval("arguments = 1;"); });"# = none := by kernel_rfl

theorem prefix_code : checked .both false r#"assert.throws(SyntaxError, function() { eval("var x; arguments = 1;"); });"# = some false := by kernel_rfl

theorem suffix_code : checked .both false r#"assert.throws(SyntaxError, function() { eval("arguments = 1; x();"); });"# = some false := by kernel_rfl

theorem other_binding : checked .both false r#"assert.throws(SyntaxError, function() { eval("name = 1;"); });"# = some false := by kernel_rfl

theorem trailing : checked .both false r#"assert.throws(SyntaxError, function() { eval("arguments = 1;"); }); call();"# = none := by kernel_rfl

theorem zero_missing : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "0", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })();
verifyProperty(a, "0", {value: 4});
assert.sameValue(log, "quiet");"# = some false := by kernel_rfl

theorem strict_get : checked .strict true r#"Object.defineProperty(Object.prototype, "callee", {value: 2, writable: false, configurable: true});
var a = (function() { return arguments; })();
assert.sameValue(typeof a.callee, "function");
verifyProperty(a,"callee",{writable: true});"# = some false := by kernel_rfl

theorem no_helper : checked .both false r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "length", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "length", {value: 1});
assert.sameValue(log, "quiet");"# = some false := by kernel_rfl

theorem unrelated_name : checked .both false r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "x", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "x", {value: 1});
assert.sameValue(log, "quiet");"# = none := by kernel_rfl

theorem arbitrary_call : checked .both false r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "0", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(call());
verifyProperty(a, "0", {value: 1});
assert.sameValue(log, "quiet");"# = none := by kernel_rfl

theorem not_same : checked .both true r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Object.prototype, "length", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(b, "length", {value: 1});
assert.sameValue(log, "quiet");"# = some false := by kernel_rfl

theorem other_proto : checked .both false r#"var log = "quiet";
var get = function() { return 4; };
var set = function(x) { log = x; };
Object.defineProperty(Array.prototype, "0", {get: get, set: set, configurable: true});
var a = (function() { return arguments; })(2);
verifyProperty(a, "0", {value: 2});
assert.sameValue(log, "quiet");"# = none := by kernel_rfl

#print axioms JsProof.Test262.ArgumentContexts.Boundary.sloppy
#print axioms JsProof.Test262.ArgumentContexts.Boundary.indirect
#print axioms JsProof.Test262.ArgumentContexts.Boundary.not_syntax
#print axioms JsProof.Test262.ArgumentContexts.Boundary.prefix_code
#print axioms JsProof.Test262.ArgumentContexts.Boundary.suffix_code
#print axioms JsProof.Test262.ArgumentContexts.Boundary.other_binding
#print axioms JsProof.Test262.ArgumentContexts.Boundary.trailing
#print axioms JsProof.Test262.ArgumentContexts.Boundary.zero_missing
#print axioms JsProof.Test262.ArgumentContexts.Boundary.strict_get
#print axioms JsProof.Test262.ArgumentContexts.Boundary.no_helper
#print axioms JsProof.Test262.ArgumentContexts.Boundary.unrelated_name
#print axioms JsProof.Test262.ArgumentContexts.Boundary.arbitrary_call
#print axioms JsProof.Test262.ArgumentContexts.Boundary.not_same
#print axioms JsProof.Test262.ArgumentContexts.Boundary.other_proto

end JsProof.Test262.ArgumentContexts.Boundary
