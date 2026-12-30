import Test262StringSpaceTrim
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSpaceTrim.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSpaceTrim.lexAll s | none
  let c ← StringSpaceTrim.parse ts
  return StringSpaceTrim.check c

theorem mixture : checked r#"var gap=String.fromCharCode(0x205F /* medium */,0xa,0x1680,0xFEFF,0x3000,0x2004);assert.sameValue(gap.trim(),"");
assert.sameValue((gap+"plum").trim(),"plum");
assert.sameValue(("sun"+gap).trim(),"sun");
assert.sameValue((gap+"a b"+gap).trim(),"a b");"# = some true := by kernel_rfl
theorem interior : checked r#"var gap=String.fromCharCode(9,0x2008);assert.sameValue(("x"+gap+"y").trim(),"x\t\u2008y");"# = some true := by kernel_rfl
theorem historical : checked r#"var gap=String.fromCharCode(0x180E);assert.sameValue(gap.trim(),"\u180e");"# = some true := by kernel_rfl
theorem modulo : checked r#"var gap=String.fromCharCode(65568,65545);assert.sameValue(gap.trim(),"");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSpaceTrim.Ordinary.mixture
#print axioms JsProof.Test262.StringSpaceTrim.Ordinary.interior
#print axioms JsProof.Test262.StringSpaceTrim.Ordinary.historical
#print axioms JsProof.Test262.StringSpaceTrim.Ordinary.modulo

end JsProof.Test262.StringSpaceTrim.Ordinary
