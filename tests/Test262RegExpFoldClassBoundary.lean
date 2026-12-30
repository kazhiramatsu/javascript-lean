import Test262RegExpFoldClassCertified
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldClass.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFoldClass.lexAll s | return false
  return (RegExpFoldClass.parse ts).isSome

theorem excluded_legacy : admitted r#"assert.compareArray(/\w/i.exec("A"),["A"]);"# = false := by kernel_rfl
theorem excluded_full : admitted r#"assert.compareArray(/ss/iu.exec("ss"),["ss"]);"# = false := by kernel_rfl
theorem excluded_union : admitted r#"assert.compareArray(/[ij]/iu.exec("j"),["j"]);"# = false := by kernel_rfl
theorem excluded_global : admitted r#"assert.compareArray(/x/giu.exec("x"),["x"]);"# = false := by kernel_rfl
theorem excluded_keyed : admitted r#"assert.compareArray(/\p{Ll}/iu.exec("a"),["a"]);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"assert.compareArray(/\w/iu.exec("_"),["_"]); x++;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldClass.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpFoldClass.Boundary.excluded_full
#print axioms JsProof.Test262.RegExpFoldClass.Boundary.excluded_union
#print axioms JsProof.Test262.RegExpFoldClass.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpFoldClass.Boundary.excluded_keyed
#print axioms JsProof.Test262.RegExpFoldClass.Boundary.excluded_tail

end JsProof.Test262.RegExpFoldClass.Boundary
