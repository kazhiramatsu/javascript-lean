import Test262RegexpFlags
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlags.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem data_sorted : checked r#"assert.sameValue(/b/iydg.flags,"dgiy");"# = some true := by kernel_rfl

theorem data_empty : checked r#"assert.sameValue(new RegExp("", "yvig").flags,"givy");"# = some true := by kernel_rfl

theorem data_update : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;var item={};item.unicodeSets=[];assert.sameValue(get.call(item),"v");item.unicodeSets=NaN;assert.sameValue(get.call(item),"");"# = some true := by kernel_rfl

theorem data_coerce : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;var item={};item.global=Symbol();item.dotAll="";item.hasIndices={};assert.sameValue(get.call(item),"dg");"# = some true := by kernel_rfl

theorem data_proto : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;assert.sameValue(get.call(RegExp.prototype),"");"# = some true := by kernel_rfl

theorem data_wrong : checked r#"assert.sameValue(/b/iydg.flags,"iydg");"# = some false := by kernel_rfl

theorem data_false : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;var item={};item.unicodeSets=[];assert.sameValue(get.call(item),"v");item.unicodeSets="1";assert.sameValue(get.call(item),"");"# = some false := by kernel_rfl

theorem data_wrong_proto : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get;assert.sameValue(get.call(RegExp.prototype),"g");"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlags.Controls

#print axioms JsProof.Test262.RegexpFlags.Controls.data_sorted
#print axioms JsProof.Test262.RegexpFlags.Controls.data_empty
#print axioms JsProof.Test262.RegexpFlags.Controls.data_update
#print axioms JsProof.Test262.RegexpFlags.Controls.data_coerce
#print axioms JsProof.Test262.RegexpFlags.Controls.data_proto
#print axioms JsProof.Test262.RegexpFlags.Controls.data_wrong
#print axioms JsProof.Test262.RegexpFlags.Controls.data_false
#print axioms JsProof.Test262.RegexpFlags.Controls.data_wrong_proto
