import Test262RegExpExecColumns
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecColumns.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpExecColumns.lexAll s | return false
  return (RegExpExecColumns.parse ts).isSome

theorem excluded_shadow : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const rx = rx.exec(letters); return rx ? [rx[0],rx.index] : null;}
assert.compareArray(project(/\p{ASCII}/u),['b',2]);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const letters = '🦊b龍🦊';function project(rx, a){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
assert.compareArray(project(/\p{ASCII}/u),['b',2]);"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return
picked ? [picked[0],picked.index] : null;}
assert.compareArray(project(/\p{ASCII}/u),['b',2]);"# = false := by kernel_rfl
theorem excluded_strict_flags : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
assert.compareArray(project(/\p{ASCII}/uv),['b',2]);"# = false := by kernel_rfl
theorem excluded_ambiguous : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
assert.compareArray(project(/\p{ASCII}/),['b',2]);"# = false := by kernel_rfl
theorem excluded_source : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const headu = /(\p{ASCII})(.)/u;const pairu = headu.exec(unbound);
assert.sameValue(pairu[1],'b','one');assert.sameValue(pairu[2],'龍','two');assert.sameValue(pairu.index,2,'start');"# = false := by kernel_rfl
theorem excluded_index : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const headu = /(\p{ASCII})(.)/u;const pairu = headu.exec(letters);
assert.sameValue(pairu[1],'b','one');assert.sameValue(pairu[0],'龍','two');assert.sameValue(pairu.index,2,'start');"# = false := by kernel_rfl
theorem excluded_typo : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const other = 'z\u{1f602}A\u{10400}';
assert.compareArray(/\P{ascii}/u.exec(other),['\u{1f602}']);
assert.compareArray(/\P{ASCII}/v.exec(other),['😂']);"# = false := by kernel_rfl
theorem excluded_control : admitted r#"const letters = '🦊b龍🦊';function project(rx){ const picked = rx.exec(letters); return picked ? [picked[0],picked.index] : null;}
const headu = /(\p{ASCII})(.)/u;const pairu = headu.exec(letters);
assert.sameValue(pairu[1],'b','one');assert.sameValue(pairu[2],'龍','two');assert.sameValue(pairu.length,2,'start');"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_strict_flags
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_ambiguous
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_source
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_typo
#print axioms JsProof.Test262.RegExpExecColumns.Boundary.excluded_control

end JsProof.Test262.RegExpExecColumns.Boundary
