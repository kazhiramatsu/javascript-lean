import Test262RegExpPairKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPairKeys.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpPairKeys.lexAll s | none
  let c ← RegExpPairKeys.parse ts
  return RegExpPairKeys.check c

theorem reverse_order : checked r#"let pat=/(?<z>p)(?<q>q)|(?<q>q)(?<z>p)/;assert.compareArray(Object.keys(pat.exec("qp").groups),["q","z"]);"# = some false := by kernel_rfl
theorem stale : checked r#"let pos="p".match(/(?<slot>p)|(?<slot>q)/d).indices;assert.compareArray(pos.groups.slot,[0,1]);pos="..q".match(/(?<slot>p)|(?<slot>q)/d).indices;assert.compareArray(pos.groups.slot,[0,1]);"# = some false := by kernel_rfl
theorem scalar_count : checked r#"assert.compareArray([0,1],/(?<v>.)/du.exec("\uD83D\uDE00").indices.groups.v);"# = some false := by kernel_rfl
theorem present : checked r#"const pat=/(?<x>p)|(?<y>q)/du;const positions=pat.exec("sq").indices;assert.sameValue(undefined,positions.groups.y);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpPairKeys.Wrong.reverse_order
#print axioms JsProof.Test262.RegExpPairKeys.Wrong.stale
#print axioms JsProof.Test262.RegExpPairKeys.Wrong.scalar_count
#print axioms JsProof.Test262.RegExpPairKeys.Wrong.present

end JsProof.Test262.RegExpPairKeys.Wrong
