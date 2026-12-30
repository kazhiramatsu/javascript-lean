import Test262RegExpMatchSlots
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchSlots.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpMatchSlots.lexAll s | none
  let c ← RegExpMatchSlots.parse ts
  return RegExpMatchSlots.check c

theorem whole_match : checked r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;assert.sameValue(ps.length,res.length);assert.compareArray(ps[0],[0,3]);assert.sameValue(src.slice(ps[0][0],ps[0][1]),res[0]);assert.compareArray(ps[1],[1,2]);assert.sameValue(src.slice(ps[1][0],ps[1][1]),res[1]);"# = some true := by kernel_rfl
theorem astral_unit : checked r#"let src="\uD83D\uDE3AZ";let res=/(.)Z/du.exec(src);let ps=res.indices;assert.compareArray(ps[1],[0,2]);assert.sameValue(src.slice(ps[1][0],ps[1][1]),res[1]);"# = some true := by kernel_rfl
theorem row_removed : checked r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;verifyProperty(ps,"1",{writable:true,configurable:true,enumerable:true});verifyProperty(ps,"0",{writable:true,configurable:true,enumerable:true});"# = some true := by kernel_rfl
theorem capture_slot : checked r#"let src="abcz";let res=/ab(c)/d.exec(src);let ps=res.indices;verifyProperty(ps,"1",{writable:true,configurable:true,enumerable:true});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpMatchSlots.Ordinary.whole_match
#print axioms JsProof.Test262.RegExpMatchSlots.Ordinary.astral_unit
#print axioms JsProof.Test262.RegExpMatchSlots.Ordinary.row_removed
#print axioms JsProof.Test262.RegExpMatchSlots.Ordinary.capture_slot

end JsProof.Test262.RegExpMatchSlots.Ordinary
