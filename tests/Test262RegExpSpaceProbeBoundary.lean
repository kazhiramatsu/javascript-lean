import Test262RegExpSpaceProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSpaceProbe.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpSpaceProbe.lexAll s | return false
  return (RegExpSpaceProbe.parse ts).isSome

theorem excluded_invalid : admitted r#"var ws=String.fromCodePoint(0x110000 /* A */,0x20,0x2029);assert.sameValue(/^\s+$/u.exec(ws)!==null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"var ws=String.fromCodePoint(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s+$/u.exec(ws)!=null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = false := by kernel_rfl
theorem excluded_star : admitted r#"var ws=String.fromCodePoint(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s*$/u.exec(ws)!==null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = false := by kernel_rfl
theorem excluded_unanchored : admitted r#"var ws=String.fromCodePoint(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s+/u.exec(ws)!==null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = false := by kernel_rfl
theorem excluded_helper : admitted r#"var ws=String.fromCharCode(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s+$/u.exec(ws)!==null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = false := by kernel_rfl
theorem excluded_wrong : admitted r#"var ws=String.fromCodePoint(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s+$/u.exec(x)!==null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var String=String.fromCodePoint(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s+$/u.exec(String)!==null,true);assert.sameValue(/^[^\S]+$/.exec(String)===null,false);"# = false := by kernel_rfl
theorem excluded_pattern : admitted r#"var ws=String.fromCodePoint(0x2001 /* A */,0x20,0x2029);assert.sameValue(/^\s+$/m.exec(ws)!==null,true);assert.sameValue(/^[^\S]+$/.exec(ws)===null,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_star
#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_unanchored
#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_helper
#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSpaceProbe.Boundary.excluded_pattern

end JsProof.Test262.RegExpSpaceProbe.Boundary
