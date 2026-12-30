import Test262RegExpCaseRendering
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseRendering.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaseRendering.lexAll s | none
  let c ← RegExpCaseRendering.parse ts
  return RegExpCaseRendering.check c

theorem ungrouped : checked r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/(?:xyz)/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = some false := by kernel_rfl
theorem kept : checked r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/XYZ/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseRendering.Wrong.ungrouped
#print axioms JsProof.Test262.RegExpCaseRendering.Wrong.kept

end JsProof.Test262.RegExpCaseRendering.Wrong
