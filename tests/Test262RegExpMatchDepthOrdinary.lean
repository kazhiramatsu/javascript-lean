import Test262RegExpMatchDepth
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchDepth.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpMatchDepth.lexAll s | none
  let c ← RegExpMatchDepth.parse ts
  return RegExpMatchDepth.check c

theorem captures : checked r#"assert.deepEqual([[0,1],[0,1],undefined],"ab".match(/(\w)(\W)?/d).indices);let d=/(?<tag>.)\k<tag>/du.exec("aa").indices.groups;assert.compareArray([0,1],d.tag);verifyProperty(d,"tag",{writable:true,configurable:true,enumerable:true});assert.sameValue("🦊".length,2);assert.sameValue(2,"\u{1f98a}".match(/./u)[0].length);assert.compareArray([0,1],"\uD83E\uDD8A".match(/./d).indices[0]);"# = some true := by kernel_rfl
theorem astral_class : checked r#"assert.deepEqual([[0,3],[0,1],[1,3]],"k🦊".match(/(\w)(\W)?/du).indices);"# = some true := by kernel_rfl
theorem new_line : checked r#"assert.deepEqual([[0,2],[0,1],[1,2]],"x\n".match(/(.)(\D)?/d).indices);"# = some true := by kernel_rfl
theorem blank_class : checked r#"assert.deepEqual([[0,1],[0,1],undefined],"x ".match(/(.)(\S)?/d).indices);"# = some true := by kernel_rfl
theorem named_surrogate : checked r#"assert.compareArray([0,2],"🦊".match(/(?<v>.)/du).indices.groups.v,"width");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpMatchDepth.Ordinary.captures
#print axioms JsProof.Test262.RegExpMatchDepth.Ordinary.astral_class
#print axioms JsProof.Test262.RegExpMatchDepth.Ordinary.new_line
#print axioms JsProof.Test262.RegExpMatchDepth.Ordinary.blank_class
#print axioms JsProof.Test262.RegExpMatchDepth.Ordinary.named_surrogate

end JsProof.Test262.RegExpMatchDepth.Ordinary
