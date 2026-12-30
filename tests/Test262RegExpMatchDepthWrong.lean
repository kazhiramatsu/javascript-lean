import Test262RegExpMatchDepth
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchDepth.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpMatchDepth.lexAll s | none
  let c ← RegExpMatchDepth.parse ts
  return RegExpMatchDepth.check c

theorem wrong_missing : checked r#"assert.deepEqual([[0,1],[0,1],[1,2]],"ab".match(/(\w)(\W)?/d).indices);"# = some false := by kernel_rfl
theorem wrong_nested : checked r#"assert.deepEqual([[0,2],[0,2]],"qt".match(/.(.)/d).indices);"# = some false := by kernel_rfl
theorem wrong_case : checked r#"let d=/(?<tag>.)\k<tag>/du.exec("aa").indices.groups;assert.compareArray([0,1],d.tag);verifyProperty(d,"tag",{writable:false,configurable:true,enumerable:true});"# = some false := by kernel_rfl
theorem wrong_length : checked r#"assert.sameValue("\u{1f98a}".match(/./)[0].length,2);"# = some false := by kernel_rfl
theorem wrong_order : checked r#"assert.compareArray([0,1],"xt".match(/.(?<v>.)/du).indices.groups.v);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpMatchDepth.Wrong.wrong_missing
#print axioms JsProof.Test262.RegExpMatchDepth.Wrong.wrong_nested
#print axioms JsProof.Test262.RegExpMatchDepth.Wrong.wrong_case
#print axioms JsProof.Test262.RegExpMatchDepth.Wrong.wrong_length
#print axioms JsProof.Test262.RegExpMatchDepth.Wrong.wrong_order

end JsProof.Test262.RegExpMatchDepth.Wrong
