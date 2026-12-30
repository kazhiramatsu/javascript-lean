import Test262RegExpDirectional
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDirectional.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpDirectional.lexAll s | none
  let c ← RegExpDirectional.parse ts
  return RegExpDirectional.check c

theorem source_order : checked r#"assert.compareArray("abcxyz".match(/(?<=(a(b)c))x/),["x","abc","b"]);"# = some true := by kernel_rfl
theorem right_greedy : checked r#"assert.compareArray(/(?<=([ab]+)([bc]+))q/.exec("abcq"),["q","a","bc"]);"# = some true := by kernel_rfl
theorem negative_empty : checked r#"assert.compareArray("aZ".match(/(?<!(\d))Z/),["Z",undefined]);"# = some true := by kernel_rfl
theorem nested_fold : checked r#"assert.compareArray("aBCD".match(/(?<=A(?=B(.)D)b)C/i),["C","C"]);"# = some true := by kernel_rfl
theorem not_yet : checked r#"assert.compareArray("ab".match(/(?<=(a)\1)b/),["b","a"]);"# = some true := by kernel_rfl
theorem neg_refuse : checked r#"assert.sameValue("ay".match(/(?<!a)y/),null);"# = some true := by kernel_rfl
theorem one_extra : checked r#"assert.compareArray(/^(a)B(?<=\1b).$/i.exec("Ab\u2412"),["Ab\u2412","A"]);"# = some true := by kernel_rfl
theorem multiline : checked r#"assert.compareArray("q\nab\nr".match(/(?<=^a)b$/m),["b"]);"# = some true := by kernel_rfl
theorem collect : checked r#"assert.compareArray("axbxx".match(/(?<=\w)x/g),["x","x","x"]);"# = some true := by kernel_rfl
theorem empty_saved : checked r#"assert.compareArray(/(?<=())a/.exec("a"),["a",""]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpDirectional.Ordinary.source_order
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.right_greedy
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.negative_empty
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.nested_fold
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.not_yet
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.neg_refuse
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.one_extra
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.multiline
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.collect
#print axioms JsProof.Test262.RegExpDirectional.Ordinary.empty_saved

end JsProof.Test262.RegExpDirectional.Ordinary
