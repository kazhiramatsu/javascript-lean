import Test262RegExpInstanceStorage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInstanceStorage.Wrong

private def checked (s : String) : Option Bool := do
  let .word "var" :: .word "r" :: .gt :: .word pat :: .semi :: rest ← lex s | none
  let .command cmd ← statement rest | none
  let initial ← create first (.literal pat)
  return (action initial cmd).isSome

theorem offset : checked r#"var r=/w/g; assert.sameValue(r.lastIndex,1);"# = some false := by kernel_rfl
theorem readonly : checked r#"var r=/p/i; assert.sameValue(Object.getOwnPropertyDescriptor(r,'lastIndex').writable,false);"# = some false := by kernel_rfl
theorem non_global : checked r#"var r=/u/; assert.sameValue(r.lastIndex,2);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpInstanceStorage.Wrong.offset
#print axioms JsProof.Test262.RegExpInstanceStorage.Wrong.readonly
#print axioms JsProof.Test262.RegExpInstanceStorage.Wrong.non_global

end JsProof.Test262.RegExpInstanceStorage.Wrong
