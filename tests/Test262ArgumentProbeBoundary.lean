import Test262ArgumentProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentProbes.Boundary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem empty : checked .both false r#""# = none := by kernel_rfl

theorem return_lf : checked .both false r#"function f() { return
arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = none := by kernel_rfl

theorem comment_break : checked .both false r#"function f() { return /*
*/ arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = none := by kernel_rfl

theorem other_call : checked .both false r#"function f() { return arguments.length; }
try { if (g() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = none := by kernel_rfl

theorem computed : checked .both false r#"function f() { return arguments[key]; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = none := by kernel_rfl

theorem shadowed : checked .both false r#"function f(arguments) { return arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = none := by kernel_rfl

theorem missing_catch : checked .both false r#"function f() { return arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } }"# = none := by kernel_rfl

theorem empty_catch : checked .both false r#"function f() { return arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) {  }"# = none := by kernel_rfl

theorem assignment : checked .both false r#"function f() { return arguments.length; }
try { if (f() = 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = none := by kernel_rfl

theorem trailing : checked .both false r#"function f() { return arguments.length; }
try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); } g();"# = none := by kernel_rfl

theorem missing_terminator : checked .both false r#"var f = function() { return arguments.length; } try { if (f() !== 0) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = none := by kernel_rfl

theorem missing_helper : checked .both false r#"var x = function() { return arguments; }();
verifyProperty(x, "callee", {enumerable: false});"# = some false := by kernel_rfl

theorem unrelated : checked .both false r#"var x = function() { return arguments; }();
assert.throws(TypeError, function() { obj.callee = {}; });"# = none := by kernel_rfl

theorem no_strict : checked .sloppy false r#"assert.throws(TypeError, function() { arguments.callee; });"# = some false := by kernel_rfl

theorem strict_read : checked .strict false r#"function f() { arguments.callee; } f();"# = some false := by kernel_rfl

theorem strict_delete : checked .strict false r#"function f() { return (delete arguments.callee); }
try { if (f() !== true) { throw new Test262Error("result"); } } catch (e) { throw new Test262Error("wrong"); }"# = some false := by kernel_rfl

theorem wrong_shadow : checked .strict false r#"function h() { var arguments = undefined; (function() { assert.sameValue(arguments.length, 0); })(); } h();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentProbes.Boundary.empty
#print axioms JsProof.Test262.ArgumentProbes.Boundary.return_lf
#print axioms JsProof.Test262.ArgumentProbes.Boundary.comment_break
#print axioms JsProof.Test262.ArgumentProbes.Boundary.other_call
#print axioms JsProof.Test262.ArgumentProbes.Boundary.computed
#print axioms JsProof.Test262.ArgumentProbes.Boundary.shadowed
#print axioms JsProof.Test262.ArgumentProbes.Boundary.missing_catch
#print axioms JsProof.Test262.ArgumentProbes.Boundary.empty_catch
#print axioms JsProof.Test262.ArgumentProbes.Boundary.assignment
#print axioms JsProof.Test262.ArgumentProbes.Boundary.trailing
#print axioms JsProof.Test262.ArgumentProbes.Boundary.missing_terminator
#print axioms JsProof.Test262.ArgumentProbes.Boundary.missing_helper
#print axioms JsProof.Test262.ArgumentProbes.Boundary.unrelated
#print axioms JsProof.Test262.ArgumentProbes.Boundary.no_strict
#print axioms JsProof.Test262.ArgumentProbes.Boundary.strict_read
#print axioms JsProof.Test262.ArgumentProbes.Boundary.strict_delete
#print axioms JsProof.Test262.ArgumentProbes.Boundary.wrong_shadow

end JsProof.Test262.ArgumentProbes.Boundary
