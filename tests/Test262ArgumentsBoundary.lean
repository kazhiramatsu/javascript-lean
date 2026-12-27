import Test262Arguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArgumentScripts.Boundary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem missing_guard : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); try { Object.defineProperty(arguments, "0", {configurable: true}); throw new Test262Error("expected error"); } catch (why) { assert.sameValue(a, 1); } } fn(1);"# = none := by kernel_rfl

theorem missing_sentinel : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); try { Object.defineProperty(arguments, "0", {configurable: true}); } catch (why) { if (!(why instanceof TypeError)) { throw new Test262Error("unexpected " + why); }  } } fn(1);"# = none := by kernel_rfl

theorem wrong_exception : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); try { Object.defineProperty(arguments, "0", {configurable: true}); throw new Test262Error("expected error"); } catch (why) { if (!(why instanceof RangeError)) { throw new Test262Error("unexpected " + why); }  } } fn(1);"# = none := by kernel_rfl

theorem handler_capture : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); try { Object.defineProperty(arguments, "0", {configurable: true}); throw new Test262Error("expected error"); } catch (why) { if (!(why instanceof TypeError)) { throw new Test262Error("unexpected " + why); } assert.sameValue(why, 1); } } fn(1);"# = none := by kernel_rfl

theorem handler_hides_parameter : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); try { Object.defineProperty(arguments, "0", {configurable: true}); throw new Test262Error("expected error"); } catch (a) { if (!(a instanceof TypeError)) { throw new Test262Error("unexpected " + a); } assert.sameValue(a, 1); } } fn(1);"# = none := by kernel_rfl

theorem handler_changes_binding : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); try { Object.defineProperty(arguments, "0", {configurable: true}); throw new Test262Error("expected error"); } catch (why) { if (!(why instanceof TypeError)) { throw new Test262Error("unexpected " + why); } a = 4; } } fn(1);"# = none := by kernel_rfl

theorem duplicate_param : checked .sloppy false r#"function fn(a, a) { assert.sameValue(a, 1); } fn(1);"# = none := by kernel_rfl

theorem shadows_argument : checked .sloppy false r#"function fn(arguments) { assert.sameValue(arguments, 1); } fn(1);"# = none := by kernel_rfl

theorem shadows_helper : checked .sloppy false r#"function fn(assert) { assert.sameValue(a, 1); } fn(1);"# = none := by kernel_rfl

theorem shadows_intrinsic : checked .sloppy false r#"function fn(Object) { assert.sameValue(a, 1); } fn(1);"# = none := by kernel_rfl

theorem callee_differs : checked .sloppy false r#"function fn(a) { assert.sameValue(a, 1); } wrong(1);"# = none := by kernel_rfl

theorem multiple_calls : checked .sloppy false r#"function fn(a) { assert.sameValue(a, 1); } fn(1); fn(2);"# = none := by kernel_rfl

theorem unsupported_actual : checked .sloppy false r#"function fn(a) { assert.sameValue(a, 1); } fn(unknown());"# = none := by kernel_rfl

theorem parameter_default : checked .sloppy false r#"function fn(a = 1) { assert.sameValue(a, 1); } fn(1);"# = none := by kernel_rfl

theorem lexical_param : checked .sloppy false r#"function fn(a) { let a = 1; assert.sameValue(a, 1); } fn(1);"# = none := by kernel_rfl

theorem lexical_var : checked .sloppy false r#"function fn(a) { let x = 1; var x = 1; assert.sameValue(a, 1); } fn(1);"# = none := by kernel_rfl

theorem arrow_newline : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, ()
=> { "use strict"; delete arguments[0]; }); } fn(1);"# = none := by kernel_rfl

theorem escaped_directive : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { "us\x65 strict"; delete arguments[0]; }); } fn(1);"# = none := by kernel_rfl

theorem broken_increment : checked .sloppy false r#"function fn(a) { let calls = 0; Object.defineProperty(arguments, "0", { set(v) { calls + = 1; }}); assert.sameValue(a, 1); } fn(1);"# = none := by kernel_rfl

theorem unobserved : checked .sloppy false r#"function fn(a) { arguments[0] = 2; } fn(1);"# = some false := by kernel_rfl

theorem wrong_strictness : checked .both false r#"function fn(a) { arguments[0] = 2; assert.sameValue(a, 2); } fn(1);"# = some false := by kernel_rfl

theorem missing_include : checked .sloppy false r#"function fn(a) { verifyProperty(arguments, "0", {value: 1}); } fn(1);"# = some false := by kernel_rfl

theorem own_arguments : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, function() { "use strict"; delete arguments[0]; }); } fn(1);"# = some false := by kernel_rfl

theorem no_exception : checked .sloppy false r#"function fn(a) { assert.throws(TypeError, () => { "use strict"; delete arguments[0]; }); } fn(1);"# = some false := by kernel_rfl

theorem wrong_directive : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {configurable: false}); assert.throws(TypeError, () => { delete arguments[0]; }); } fn(1);"# = some false := by kernel_rfl

theorem closure_increments_param : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", { set(v) { a += 1; }}); arguments[0] = 4; assert.sameValue(a, 1); } fn(1);"# = some false := by kernel_rfl

theorem local_closure_updates_param : checked .sloppy false r#"function fn(a) { function set(v) { a = v; } assert.sameValue(a, 1); } fn(1);"# = some false := by kernel_rfl

theorem closure_reads_param : checked .sloppy false r#"function fn(a) { Object.defineProperty(arguments, "0", {get: function() { return a; }}); assert.sameValue(a, 1); } fn(1);"# = some false := by kernel_rfl

theorem nested_lexical_escape : checked .sloppy false r#"function fn(a) { var x = (function() { return arguments; })(); assert.sameValue(a, 1); } fn(1);"# = some false := by kernel_rfl

theorem unsupported_poison : checked .strict false r#"function fn(a) { assert.sameValue(arguments.callee, undefined); } fn(1);"# = some false := by kernel_rfl

theorem wrong_snapshot : checked .strict false r#"function fn(a) { var desc = Object.getOwnPropertyDescriptor(arguments, "callee"); assert.sameValue(desc.writable, true); } fn(1);"# = some false := by kernel_rfl

theorem strict_write : checked .strict false r#"function fn(a) { Object.defineProperty(arguments, "0", {writable: false}); arguments[0] = 6; assert.sameValue(a, 1); } fn(1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentScripts.Boundary.missing_guard
#print axioms JsProof.Test262.ArgumentScripts.Boundary.missing_sentinel
#print axioms JsProof.Test262.ArgumentScripts.Boundary.wrong_exception
#print axioms JsProof.Test262.ArgumentScripts.Boundary.handler_capture
#print axioms JsProof.Test262.ArgumentScripts.Boundary.handler_hides_parameter
#print axioms JsProof.Test262.ArgumentScripts.Boundary.handler_changes_binding
#print axioms JsProof.Test262.ArgumentScripts.Boundary.duplicate_param
#print axioms JsProof.Test262.ArgumentScripts.Boundary.shadows_argument
#print axioms JsProof.Test262.ArgumentScripts.Boundary.shadows_helper
#print axioms JsProof.Test262.ArgumentScripts.Boundary.shadows_intrinsic
#print axioms JsProof.Test262.ArgumentScripts.Boundary.callee_differs
#print axioms JsProof.Test262.ArgumentScripts.Boundary.multiple_calls
#print axioms JsProof.Test262.ArgumentScripts.Boundary.unsupported_actual
#print axioms JsProof.Test262.ArgumentScripts.Boundary.parameter_default
#print axioms JsProof.Test262.ArgumentScripts.Boundary.lexical_param
#print axioms JsProof.Test262.ArgumentScripts.Boundary.lexical_var
#print axioms JsProof.Test262.ArgumentScripts.Boundary.arrow_newline
#print axioms JsProof.Test262.ArgumentScripts.Boundary.escaped_directive
#print axioms JsProof.Test262.ArgumentScripts.Boundary.broken_increment
#print axioms JsProof.Test262.ArgumentScripts.Boundary.unobserved
#print axioms JsProof.Test262.ArgumentScripts.Boundary.wrong_strictness
#print axioms JsProof.Test262.ArgumentScripts.Boundary.missing_include
#print axioms JsProof.Test262.ArgumentScripts.Boundary.own_arguments
#print axioms JsProof.Test262.ArgumentScripts.Boundary.no_exception
#print axioms JsProof.Test262.ArgumentScripts.Boundary.wrong_directive
#print axioms JsProof.Test262.ArgumentScripts.Boundary.closure_increments_param
#print axioms JsProof.Test262.ArgumentScripts.Boundary.local_closure_updates_param
#print axioms JsProof.Test262.ArgumentScripts.Boundary.closure_reads_param
#print axioms JsProof.Test262.ArgumentScripts.Boundary.nested_lexical_escape
#print axioms JsProof.Test262.ArgumentScripts.Boundary.unsupported_poison
#print axioms JsProof.Test262.ArgumentScripts.Boundary.wrong_snapshot
#print axioms JsProof.Test262.ArgumentScripts.Boundary.strict_write

end JsProof.Test262.ArgumentScripts.Boundary
