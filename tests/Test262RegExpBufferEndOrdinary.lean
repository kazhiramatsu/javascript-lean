import Test262RegExpBufferTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferEnd.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpBufferTable.lexAll s | none
  let c ← RegExpBufferTable.parse ts
  return RegExpBufferTable.check .stop c

theorem last : checked r#"assert.sameValue(/\z/um.exec("aa")[0],"","after final");"# = some true := by kernel_rfl
theorem width : checked r#"var terminators = [
["\r","tag0"],
["\n","tag1"],
];
for (var i=0;i<terminators.length;i++) {
var lts=terminators[i][0],desc=terminators[i][1];
assert.sameValue(/\z/v.exec("p"+lts).index,1+lts.length,desc);}"# = some true := by kernel_rfl
theorem failed : checked r#"assert(!new RegExp("p\\z","um").test("p\r"),"last line");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferEnd.Ordinary.last
#print axioms JsProof.Test262.RegExpBufferEnd.Ordinary.width
#print axioms JsProof.Test262.RegExpBufferEnd.Ordinary.failed

end JsProof.Test262.RegExpBufferEnd.Ordinary
