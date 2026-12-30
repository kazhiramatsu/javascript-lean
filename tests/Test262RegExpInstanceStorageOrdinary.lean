import Test262RegExpInstanceStorage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInstanceStorage.Ordinary

private def checked (s : String) : Option Bool := do
  let .word "var" :: .word "r" :: .gt :: .word pat :: .semi :: rest ← lex s | none
  let .command cmd ← statement rest | none
  let initial ← create first (.literal pat)
  return (action initial cmd).isSome

theorem initial : checked r#"var r=/z/g; assert.sameValue(r.lastIndex,0);"# = some true := by kernel_rfl
theorem enumerated : checked r#"var r=/x/mi; assert.sameValue(Object.getOwnPropertyDescriptor(r,'lastIndex').writable,true);"# = some true := by kernel_rfl
theorem flags : checked r#"var r=/(?:)/; assert.sameValue(r.lastIndex,0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpInstanceStorage.Ordinary.initial
#print axioms JsProof.Test262.RegExpInstanceStorage.Ordinary.enumerated
#print axioms JsProof.Test262.RegExpInstanceStorage.Ordinary.flags

end JsProof.Test262.RegExpInstanceStorage.Ordinary
