import Test262RegExpFlagArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagArgument.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagArgument.lexAll s | none
  let c ← RegExpFlagArgument.parse ts
  return RegExpFlagArgument.check c

theorem calls : checked r#"assert.sameValue(RegExp(/word/ig).flags,"gi");assert.sameValue(RegExp(/word/ig,undefined).flags,"gi");assert.sameValue(RegExp(/word/ig,"y").flags,"y");assert.sameValue(new RegExp(/word/my,"").flags,"");assert.throws(SyntaxError,()=>RegExp(/ab/,null));assert.throws(SyntaxError,()=>RegExp(/ab/,"qq"));"# = some true := by kernel_rfl
theorem changes : checked r#"assert.sameValue(/xyz/.compile("A","m").flags,"m");assert.sameValue(/xyz/.compile(/zz/g,undefined).flags,"g");assert.throws(TypeError,()=>/xyz/.compile(/zz/g,null));"# = some true := by kernel_rfl
theorem denied : checked r#"assert.throws(TypeError,()=>/a/.compile(/x/,""));assert.throws(TypeError,()=>/a/.compile(/x/,"xyz"));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagArgument.Ordinary.calls
#print axioms JsProof.Test262.RegExpFlagArgument.Ordinary.changes
#print axioms JsProof.Test262.RegExpFlagArgument.Ordinary.denied

end JsProof.Test262.RegExpFlagArgument.Ordinary
