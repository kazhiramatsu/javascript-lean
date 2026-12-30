import Test262RegExpExecColumns
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecColumns.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecColumns.lexAll s | none
  let c ← RegExpExecColumns.parse ts
  return RegExpExecColumns.check c

theorem flags : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
assert.compareArray(project(/\p{ASCII}/u),['b',2]);
assert.compareArray(project(/\p{Script=Han}/v),['龍',3]);"# = some true := by kernel_rfl
theorem missing : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
assert.sameValue(project(/m/u),null);"# = some true := by kernel_rfl
theorem captures_v : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const headv = /(\p{ASCII})(.)/v;const pairv = headv.exec(letters);
assert.sameValue(pairv[1],'b','one');assert.sameValue(pairv[2],'龍','two');assert.sameValue(pairv.index,2,'start');"# = some true := by kernel_rfl
theorem inverted : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const other = 'z\u{1f602}A\u{10400}';
assert.compareArray(/\P{ASCII}/u.exec(other),['\u{1f602}']);
assert.compareArray(/\P{ASCII}/v.exec(other),['😂']);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecColumns.Ordinary.flags
#print axioms JsProof.Test262.RegExpExecColumns.Ordinary.missing
#print axioms JsProof.Test262.RegExpExecColumns.Ordinary.captures_v
#print axioms JsProof.Test262.RegExpExecColumns.Ordinary.inverted

end JsProof.Test262.RegExpExecColumns.Ordinary
