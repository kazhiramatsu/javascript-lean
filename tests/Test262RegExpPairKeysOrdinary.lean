import Test262RegExpPairKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPairKeys.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpPairKeys.lexAll s | none
  let c ← RegExpPairKeys.parse ts
  return RegExpPairKeys.check c

theorem retain : checked r#"let pat=/(?<z>p)(?<q>q)|(?<q>q)(?<z>p)/;assert.compareArray(Object.keys(pat.exec("pq").groups),["z","q"]);assert.compareArray(Object.keys(pat.exec("qp").groups),["z","q"]);"# = some true := by kernel_rfl
theorem changed : checked r#"let pos="p".match(/(?<slot>p)|(?<slot>q)/d).indices;assert.compareArray(pos.groups.slot,[0,1]);pos="..q".match(/(?<slot>p)|(?<slot>q)/d).indices;assert.compareArray(pos.groups.slot,[2,3]);"# = some true := by kernel_rfl
theorem unmatched : checked r#"const pat=/(?<x>p)|(?<y>q)/du;const positions=pat.exec("sq").indices;assert.compareArray([1,2],positions.groups.y);assert.sameValue(undefined,positions.groups.x);"# = some true := by kernel_rfl
theorem unicode_key : checked r#"assert.compareArray([0,2],/(?<\u{03c0}>.)/ud.exec("\uD83D\uDE00").indices.groups.π);"# = some true := by kernel_rfl
theorem continuation : checked r#"assert.compareArray([1,2],/(?<$𐒤>q)/du.exec("pq").indices.groups.$𐒤);"# = some true := by kernel_rfl
theorem joiner : checked r#"assert.compareArray([0,1],/(?<_\u200D>r)/du.exec("ry").indices.groups._\u200D);"# = some true := by kernel_rfl
theorem middle : checked r#"assert.compareArray([1,3],/(?<ಠ_ಠ>qr)/du.exec("pqr").indices.groups.ಠ_ಠ);"# = some true := by kernel_rfl
theorem span : checked r#"let pos=/(?<p>.)(?<q>.)/d.exec("xy").indices;assert.compareArray(pos.groups.p,[0,1]);assert.compareArray(pos.groups.q,[1,2]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.retain
#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.changed
#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.unmatched
#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.unicode_key
#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.continuation
#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.joiner
#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.middle
#print axioms JsProof.Test262.RegExpPairKeys.Ordinary.span

end JsProof.Test262.RegExpPairKeys.Ordinary
