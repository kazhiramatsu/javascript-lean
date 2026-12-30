import Test262RegExpGuarded
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGuarded.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGuarded.lexAll s | none
  let c ← RegExpGuarded.parse ts
  return RegExpGuarded.check c

theorem retained : checked r#"var gcgcz=/((?:D)+)((?:.)*)/; assert.compareArray(["DDQ","DD","Q"],gcgcz.exec("DDQ"));"# = some true := by kernel_rfl
theorem lower : checked r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue(/k{14,16}a/.test("kkk"), false); } catch(e) {}"# = some true := by kernel_rfl
theorem direct : checked r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue("".match(/.{19}37/), null); } catch(e) {}"# = some true := by kernel_rfl
theorem printed : checked r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue("".match(/(?:(?=y)).{25,}/ + ""), null); } catch(e) {}"# = some true := by kernel_rfl
theorem catch_followed : checked r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue(/h{25}/.test("h"), false); } catch(e) {}assert.compareArray(["DDQ","DD","Q"],gcgcz.exec("DDQ"));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpGuarded.Ordinary.retained
#print axioms JsProof.Test262.RegExpGuarded.Ordinary.lower
#print axioms JsProof.Test262.RegExpGuarded.Ordinary.direct
#print axioms JsProof.Test262.RegExpGuarded.Ordinary.printed
#print axioms JsProof.Test262.RegExpGuarded.Ordinary.catch_followed

end JsProof.Test262.RegExpGuarded.Ordinary
