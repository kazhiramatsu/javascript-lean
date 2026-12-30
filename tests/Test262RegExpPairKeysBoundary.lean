import Test262RegExpPairKeys
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPairKeys.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpPairKeys.lexAll s | return false
  return (RegExpPairKeys.parse ts).isSome

theorem excluded_not_indexed : admitted r#"assert.compareArray([0,1],/(?<x>p)/u.exec("p").indices.groups.x);"# = false := by kernel_rfl
theorem excluded_bad_form : admitted r#"assert.compareArray([0,1],/(?<\u0033>p)/du.exec("p").indices.groups.x);"# = false := by kernel_rfl
theorem excluded_dot_escape : admitted r#"assert.compareArray([0,1],/(?<x>p)/du.exec("p").indices.groups.\u0034);"# = false := by kernel_rfl
theorem excluded_redeclare : admitted r#"const pat=/(?<x>p)/d;const pat=pat.exec("p").indices;assert.compareArray([0,1],pat.groups.x);"# = false := by kernel_rfl
theorem excluded_key_shadow : admitted r#"let Object=/(?<x>p)/;assert.compareArray(Object.keys(Object.exec("p").groups),["x"]);"# = false := by kernel_rfl
theorem excluded_redirect : admitted r#"let pos="q".match(/(?<q>q)/d).indices;assert.compareArray(other.groups.q,[0,1]);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"let pos="q".match(/(?<q>q)/d).indices;assert.compareArray(pos.groups.q,[0,1]);other="p".match(/(?<p>p)/d).indices;assert.compareArray(other.groups.p,[0,1]);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"let pat=/(?<z>p)(?<q>q)|(?<q>q)(?<z>p)/;assert.compareArray(Object.keys(pat.exec("pq").groups),["z","q"]);assert.compareArray(Object.keys(pat.exec("qp").groups),["z","q"]);done();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_not_indexed
#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_bad_form
#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_dot_escape
#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_redeclare
#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_key_shadow
#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_redirect
#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpPairKeys.Boundary.excluded_trailing

end JsProof.Test262.RegExpPairKeys.Boundary
