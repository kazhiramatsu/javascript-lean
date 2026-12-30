import Test262RegExpMeasured
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMeasured.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpMeasured.lexAll s | none
  let c ← RegExpMeasured.parse ts
  return RegExpMeasured.check c

theorem save_tail : checked r#"let kept="ppqq".match(/(?:(?:(?<w>p)|(?<w>q))\k<w>){2}/);assert.compareArray(kept,["ppqq",undefined,"q"]);assert.sameValue(kept.groups.w,"q");"# = some true := by kernel_rfl
theorem clear : checked r#"assert.compareArray(/^(?:(?<n>p)|(?<n>q)|z){2}\k<n>$/.exec("pz"),["pz",undefined,undefined]);"# = some true := by kernel_rfl
theorem no_stale : checked r#"assert.sameValue("pzp".match(/^(?:(?<n>p)|(?<n>q)|z){2}\k<n>$/),null);"# = some true := by kernel_rfl
theorem number : checked r#"assert.compareArray(/(\w)\1/.exec("abb"),["bb","b"]);"# = some true := by kernel_rfl
theorem scalar : checked r#"assert.compareArray("\uD83D\uDE00".match(/(.)/du),["\uD83D\uDE00","\uD83D\uDE00"]);"# = some true := by kernel_rfl
theorem number_absent : checked r#"assert.compareArray(/^(?:(\d)|(p))\1$/.exec("p"),["p",undefined,"p"]);"# = some true := by kernel_rfl
theorem order : checked r#"assert.compareArray(/(?<q>p)|(?<q>r)/d.exec("rp"),["r",undefined,"r"]);"# = some true := by kernel_rfl
theorem complete_scalar : checked r#"assert.sameValue(/^(.)\1/u.exec("\uD83D\uD83D\uDE00"),null);"# = some true := by kernel_rfl
theorem whole_name : checked r#"assert.sameValue("\uD800\uD800\uDC00".match(/^(?<x>.)\k<x>/u),null);"# = some true := by kernel_rfl
theorem units : checked r#"assert.compareArray(/^(.)\1/.exec("\uD800\uD800\uDC00"),["\uD800\uD800","\uD800"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpMeasured.Ordinary.save_tail
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.clear
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.no_stale
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.number
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.scalar
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.number_absent
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.order
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.complete_scalar
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.whole_name
#print axioms JsProof.Test262.RegExpMeasured.Ordinary.units

end JsProof.Test262.RegExpMeasured.Ordinary
