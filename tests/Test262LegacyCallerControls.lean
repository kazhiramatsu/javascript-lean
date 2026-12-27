import Test262LegacyCaller
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LegacyCaller.Controls

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem direct : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = some true := by kernel_rfl

theorem indirect : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { var parent = arguments.callee.caller; parent(true); }
}
f();
assert(done);"# = some true := by kernel_rfl

theorem wrong_outer : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = false; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = some false := by kernel_rfl

theorem wrong_detached : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = false; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { var parent = arguments.callee.caller; parent(true); }
}
f();
assert(done);"# = some false := by kernel_rfl

theorem missing_fails : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = false; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = some false := by kernel_rfl

theorem flag_false : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { var parent = arguments.callee.caller; parent(false); }
}
f();
assert(done);"# = some false := by kernel_rfl

theorem wrong_mode : checked .strict false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = some false := by kernel_rfl

theorem strict_required : checked .both false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = some false := by kernel_rfl

theorem starts_true : checked .sloppy false r#"var done = true;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = some false := by kernel_rfl

theorem wrong_parent : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { f(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = none := by kernel_rfl

theorem wrong_property : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.foo.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = none := by kernel_rfl

theorem captured_result : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { var done = arguments.callee.caller; done(true); }
}
f();
assert(done);"# = none := by kernel_rfl

theorem wrong_alias : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { var parent = arguments.callee.caller; other(true); }
}
f();
assert(done);"# = none := by kernel_rfl

theorem extra : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done); done = false;"# = none := by kernel_rfl

theorem collision : checked .sloppy false r#"var x = false;
function f(x) { if (x !== true) { g(); } else { x = true; } }
function g() {
  if (arguments.callee.caller === undefined) { x = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(x);"# = none := by kernel_rfl

theorem trivial : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(true);"# = none := by kernel_rfl

theorem wrong_operator : checked .sloppy false r#"var done = false;
function f(x) { if (x != = true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === undefined) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = none := by kernel_rfl

theorem other_caller : checked .sloppy false r#"var done = false;
function f(x) { if (x !== true) { g(); } else { done = true; } }
function g() {
  if (arguments.callee.caller === null) { done = true; }
  else { arguments.callee.caller(true); }
}
f();
assert(done);"# = none := by kernel_rfl

#print axioms JsProof.Test262.LegacyCaller.Controls.direct
#print axioms JsProof.Test262.LegacyCaller.Controls.indirect
#print axioms JsProof.Test262.LegacyCaller.Controls.wrong_outer
#print axioms JsProof.Test262.LegacyCaller.Controls.wrong_detached
#print axioms JsProof.Test262.LegacyCaller.Controls.missing_fails
#print axioms JsProof.Test262.LegacyCaller.Controls.flag_false
#print axioms JsProof.Test262.LegacyCaller.Controls.wrong_mode
#print axioms JsProof.Test262.LegacyCaller.Controls.strict_required
#print axioms JsProof.Test262.LegacyCaller.Controls.starts_true
#print axioms JsProof.Test262.LegacyCaller.Controls.wrong_parent
#print axioms JsProof.Test262.LegacyCaller.Controls.wrong_property
#print axioms JsProof.Test262.LegacyCaller.Controls.captured_result
#print axioms JsProof.Test262.LegacyCaller.Controls.wrong_alias
#print axioms JsProof.Test262.LegacyCaller.Controls.extra
#print axioms JsProof.Test262.LegacyCaller.Controls.collision
#print axioms JsProof.Test262.LegacyCaller.Controls.trivial
#print axioms JsProof.Test262.LegacyCaller.Controls.wrong_operator
#print axioms JsProof.Test262.LegacyCaller.Controls.other_caller

end JsProof.Test262.LegacyCaller.Controls
