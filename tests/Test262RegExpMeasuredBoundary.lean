import Test262RegExpMeasured
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMeasured.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpMeasured.lexAll s | return false
  return (RegExpMeasured.parse ts).isSome

theorem excluded_same_sequence : admitted r#"assert.sameValue(/(?<a>x)(?<a>y)/.exec("z"),null);"# = false := by kernel_rfl
theorem excluded_unknown_name : admitted r#"assert.sameValue(/(?<b>x)\k<a>/.exec("z"),null);"# = false := by kernel_rfl
theorem excluded_number_bounds : admitted r#"assert.sameValue(/(x)\2/u.exec("z"),null);"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"assert.sameValue(/(.)/gg.exec(""),null);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let assert=/(?<k>x)/.exec("x");assert.compareArray(assert,["x","x"]);assert.sameValue(assert.groups.k,"x");"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"let kept=/(?<d>q)/.exec("q");assert.compareArray(kept,["q","q"]);assert.sameValue(other.groups.d,"q");"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"let kept="ppqq".match(/(?:(?:(?<w>p)|(?<w>q))\k<w>){2}/);assert.compareArray(kept,["ppqq",undefined,"q"]);assert.sameValue(kept.groups.w,"q");let kept="ppqq".match(/(?:(?:(?<w>p)|(?<w>q))\k<w>){2}/);assert.compareArray(kept,["ppqq",undefined,"q"]);assert.sameValue(kept.groups.w,"q");"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"assert.sameValue(/x/.exec("q"),null);f();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_same_sequence
#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_unknown_name
#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_number_bounds
#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpMeasured.Boundary.excluded_tail

end JsProof.Test262.RegExpMeasured.Boundary
