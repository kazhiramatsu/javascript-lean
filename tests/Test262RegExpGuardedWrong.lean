import Test262RegExpGuarded
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGuarded.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGuarded.lexAll s | none
  let c ← RegExpGuarded.parse ts
  return RegExpGuarded.check c

theorem bad_capture : checked r#"var gcgcz=/((?:D)+)((?:.)*)/; assert.compareArray(["DDQ","D","Q"],gcgcz.exec("DDQ"));"# = some false := by kernel_rfl
theorem bad_after : checked r#"var gcgcz=/((?:D)+)((?:.)*)/; try { assert.sameValue("".match(/.{13}2/), null); } catch(e) {}assert.compareArray(["DDQ","DD","X"],gcgcz.exec("DDQ"));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGuarded.Wrong.bad_capture
#print axioms JsProof.Test262.RegExpGuarded.Wrong.bad_after

end JsProof.Test262.RegExpGuarded.Wrong
