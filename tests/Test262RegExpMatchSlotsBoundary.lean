import Test262RegExpMatchSlots
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchSlots.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpMatchSlots.lexAll s | return false
  return (RegExpMatchSlots.parse ts).isSome

theorem excluded_cross_row : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;assert.sameValue(src.slice(ps[1][0],ps[0][1]),res[1]);"# = false := by kernel_rfl
theorem excluded_swapped : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;assert.sameValue(src.slice(ps[0][1],ps[0][1]),res[0]);"# = false := by kernel_rfl
theorem excluded_mismatch : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;assert.sameValue(src.slice(ps[0][0],ps[0][1]),res[1]);"# = false := by kernel_rfl
theorem excluded_unindexed : admitted r#"let src="abcz";let res=/a(b)c/.exec(src);let ps=res.indices;assert.sameValue(ps.length,res.length);"# = false := by kernel_rfl
theorem excluded_inherited : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;verifyProperty(ps,"length",{writable:true,configurable:true,enumerable:true});"# = false := by kernel_rfl
theorem excluded_helpers : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;verifyProperty(ps,"0",{writable:true,configurable:true,enumerable:true});assert.sameValue(ps.length,res.length);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let verifyProperty=res.indices;verifyProperty(verifyProperty,"0",{writable:true,configurable:true,enumerable:true});"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let src=res.indices;assert.sameValue(ps.length,res.length);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;assert.sameValue(ps.length,res.length);res=ps;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_cross_row
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_swapped
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_unindexed
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_inherited
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_helpers
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpMatchSlots.Boundary.excluded_extra

end JsProof.Test262.RegExpMatchSlots.Boundary
