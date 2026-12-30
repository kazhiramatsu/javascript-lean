import Test262RegExpCaseRendering
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseRendering.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaseRendering.lexAll s | none
  let c ← RegExpCaseRendering.parse ts
  return RegExpCaseRendering.check c

theorem lower : checked r#"var __reg=new RegExp('XYZ');
__reg.toLowerCase=String.prototype.toLowerCase;
if (__reg.toLowerCase() !== '/xyz/') {
  throw new Test262Error('mixed ' + __reg.toLowerCase());
}"# = some true := by kernel_rfl
theorem upper : checked r#"var __reg=new RegExp('fgh');
__reg.toUpperCase=String.prototype.toUpperCase;
if (__reg.toUpperCase() !== '/FGH/') {
  throw new Test262Error('mixed ' + __reg.toUpperCase());
}"# = some true := by kernel_rfl
theorem localized_lo : checked r#"var __reg=new RegExp('Tuv');
__reg.toLocaleLowerCase=String.prototype.toLocaleLowerCase;
if (__reg.toLocaleLowerCase() !== '/tuv/') {
  throw new Test262Error('mixed ' + __reg.toLocaleLowerCase());
}"# = some true := by kernel_rfl
theorem localized_hi : checked r#"var __reg=new RegExp('qrr');
__reg.toLocaleUpperCase=String.prototype.toLocaleUpperCase;
if (__reg.toLocaleUpperCase() !== '/QRR/') {
  throw new Test262Error('mixed ' + __reg.toLocaleUpperCase());
}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseRendering.Ordinary.lower
#print axioms JsProof.Test262.RegExpCaseRendering.Ordinary.upper
#print axioms JsProof.Test262.RegExpCaseRendering.Ordinary.localized_lo
#print axioms JsProof.Test262.RegExpCaseRendering.Ordinary.localized_hi

end JsProof.Test262.RegExpCaseRendering.Ordinary
