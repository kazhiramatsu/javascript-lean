import Test262RegExpSpaceProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSpaceProbe.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSpaceProbe.lexAll s | none
  let c ← RegExpSpaceProbe.parse ts
  return RegExpSpaceProbe.check c

theorem separators : checked r#"var ws=String.fromCodePoint(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s+$/u.exec(ws)!==null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = some true := by kernel_rfl
theorem empty : checked r#"var arg=String.fromCodePoint();assert.sameValue(/^\S+$/u.exec(arg)===null,true);"# = some true := by kernel_rfl
theorem astral : checked r#"var xs=String.fromCodePoint(0x1F600);assert.sameValue(/^[\S]+$/u.exec(xs)!==null,true);"# = some true := by kernel_rfl
theorem mixed : checked r#"var xs=String.fromCodePoint(9,65);assert.sameValue(/^[\s]+$/.exec(xs)!==null,false);"# = some true := by kernel_rfl
theorem nul : checked r#"var ws=String.fromCodePoint(0x0000);assert.sameValue(/^[^\s]+$/u.exec(ws)!==null,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSpaceProbe.Ordinary.separators
#print axioms JsProof.Test262.RegExpSpaceProbe.Ordinary.empty
#print axioms JsProof.Test262.RegExpSpaceProbe.Ordinary.astral
#print axioms JsProof.Test262.RegExpSpaceProbe.Ordinary.mixed
#print axioms JsProof.Test262.RegExpSpaceProbe.Ordinary.nul

end JsProof.Test262.RegExpSpaceProbe.Ordinary
