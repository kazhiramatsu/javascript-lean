import Test262Unmapped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UnmappedScripts.Boundary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← parseProgram ts
  return check m helper p

theorem no_rest : checked .both false r#"var out; function f(a, b) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem dots : checked .both false r#"var out; function f(a, . . . b) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem rest_comma : checked .both false r#"var out; function f(a, ...b,) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem duplicate : checked .both false r#"var out; function f(a, ...a) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem reserved : checked .both false r#"var out; function f(a, ...arguments) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem effectful : checked .both false r#"var out; function f(a, b = foo()) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem shadow : checked .both false r#"var out; function f(a, ...out) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem other : checked .both false r#"var out; function f(a, ...b) { arguments[0] = 8; out = a; } g(1); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem unknown_input : checked .both false r#"var out; function f(a, ...b) { arguments[0] = 8; out = a; } f(g()); assert.sameValue(out, 1);"# = none := by kernel_rfl

theorem wrong_output : checked .both false r#"var out; function f(a, ...b) { arguments[0] = 8; out = a; } f(1); assert.sameValue(a, 1);"# = none := by kernel_rfl

theorem trailing : checked .both false r#"var out; function f(a, ...b) { arguments[0] = 8; out = a; } f(1); assert.sameValue(out, 1); foo();"# = none := by kernel_rfl

theorem missing_export : checked .both false r#"var out; function f(a, ...b) { arguments[0] = 8;  } f(1); assert.sameValue(out, 1);"# = some false := by kernel_rfl

theorem strict_delete : checked .strict false r#"function f() { assert.sameValue(delete arguments, false); } f();"# = some false := by kernel_rfl

theorem escaped : checked .sloppy false r#"(function() { "use stri\x63t"; assert.sameValue(arguments[0], 1); }(1));"# = none := by kernel_rfl

#print axioms JsProof.Test262.UnmappedScripts.Boundary.no_rest
#print axioms JsProof.Test262.UnmappedScripts.Boundary.dots
#print axioms JsProof.Test262.UnmappedScripts.Boundary.rest_comma
#print axioms JsProof.Test262.UnmappedScripts.Boundary.duplicate
#print axioms JsProof.Test262.UnmappedScripts.Boundary.reserved
#print axioms JsProof.Test262.UnmappedScripts.Boundary.effectful
#print axioms JsProof.Test262.UnmappedScripts.Boundary.shadow
#print axioms JsProof.Test262.UnmappedScripts.Boundary.other
#print axioms JsProof.Test262.UnmappedScripts.Boundary.unknown_input
#print axioms JsProof.Test262.UnmappedScripts.Boundary.wrong_output
#print axioms JsProof.Test262.UnmappedScripts.Boundary.trailing
#print axioms JsProof.Test262.UnmappedScripts.Boundary.missing_export
#print axioms JsProof.Test262.UnmappedScripts.Boundary.strict_delete
#print axioms JsProof.Test262.UnmappedScripts.Boundary.escaped

end JsProof.Test262.UnmappedScripts.Boundary
