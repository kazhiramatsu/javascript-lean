import Test262RegExpCaseRendering
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseRendering.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCaseRendering.lexAll s | return false
  return (RegExpCaseRendering.parse ts).isSome

theorem excluded_other_src : admitted r#"var __reg=new String('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = false := by kernel_rfl
theorem excluded_keyword : admitted r#"var __reg=RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = false := by kernel_rfl
theorem excluded_assignment : admitted r#"var __reg=new RegExp('XYZ');
__reg.toUpperCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = false := by kernel_rfl
theorem excluded_condition : admitted r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toUpperCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = false := by kernel_rfl
theorem excluded_second_call : admitted r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toUpperCase());
}"# = false := by kernel_rfl
theorem excluded_rest : admitted r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}__reg=2;"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw
new Test262Error('mixed ' + __reg.toLowerCase());
}"# = false := by kernel_rfl
theorem excluded_wrong_class : admitted r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new TypeError('mixed ' + __reg.toLowerCase());
}"# = false := by kernel_rfl
theorem excluded_flags : admitted r#"var __reg=new RegExp('XYZ','g');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_other_src
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_keyword
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_assignment
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_condition
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_second_call
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_rest
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_wrong_class
#print axioms JsProof.Test262.RegExpCaseRendering.Boundary.excluded_flags

end JsProof.Test262.RegExpCaseRendering.Boundary
