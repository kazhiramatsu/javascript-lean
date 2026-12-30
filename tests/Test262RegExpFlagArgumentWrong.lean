import Test262RegExpFlagArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagArgument.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagArgument.lexAll s | none
  let c ← RegExpFlagArgument.parse ts
  return RegExpFlagArgument.check c

theorem wrong_kind : checked r#"assert.throws(SyntaxError,()=>/aa/.compile(/b/,"bad"));"# = some false := by kernel_rfl
theorem original : checked r#"assert.sameValue(RegExp(/bar/g,"mi").flags,"g");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagArgument.Wrong.wrong_kind
#print axioms JsProof.Test262.RegExpFlagArgument.Wrong.original

end JsProof.Test262.RegExpFlagArgument.Wrong
