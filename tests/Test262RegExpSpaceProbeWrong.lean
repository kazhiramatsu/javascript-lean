import Test262RegExpSpaceProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSpaceProbe.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSpaceProbe.lexAll s | none
  let c ← RegExpSpaceProbe.parse ts
  return RegExpSpaceProbe.check c

theorem nel : checked r#"var ws=String.fromCodePoint(0x0085);assert.sameValue(/^\s+$/u.exec(ws)!==null,true);"# = some false := by kernel_rfl
theorem negative : checked r#"var ws=String.fromCodePoint(10);assert.sameValue(/^\S+$/.exec(ws)===null,false);"# = some false := by kernel_rfl
theorem tail : checked r#"var x=String.fromCodePoint(10,65);assert.sameValue(/^\s+$/u.exec(x)!==null,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSpaceProbe.Wrong.nel
#print axioms JsProof.Test262.RegExpSpaceProbe.Wrong.negative
#print axioms JsProof.Test262.RegExpSpaceProbe.Wrong.tail

end JsProof.Test262.RegExpSpaceProbe.Wrong
