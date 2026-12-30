import Test262RegExpExecColumns
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecColumns.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpExecColumns.lexAll s | none
  let c ← RegExpExecColumns.parse ts
  return RegExpExecColumns.check c

theorem offset : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
assert.compareArray(project(/\p{ASCII}/u),['b',1]);"# = some false := by kernel_rfl
theorem present : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
assert.sameValue(project(/b/u),null);"# = some false := by kernel_rfl
theorem index_wrong : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const headu = /(\p{ASCII})(.)/u;const pairu = headu.exec(letters);
assert.sameValue(pairu[1],'b','one');assert.sameValue(pairu[2],'龍','two');assert.sameValue(pairu.index,1,'start');"# = some false := by kernel_rfl
theorem negated : checked r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const other = 'z\u{1f602}A\u{10400}';
assert.compareArray(/\P{ASCII}/u.exec(other),['\u{1f602}']);
assert.compareArray(/\P{ASCII}/v.exec(other),['z']);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecColumns.Wrong.offset
#print axioms JsProof.Test262.RegExpExecColumns.Wrong.present
#print axioms JsProof.Test262.RegExpExecColumns.Wrong.index_wrong
#print axioms JsProof.Test262.RegExpExecColumns.Wrong.negated

end JsProof.Test262.RegExpExecColumns.Wrong
