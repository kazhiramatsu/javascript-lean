import Test262RegExpMatchSlots
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchSlots.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpMatchSlots.lexAll s | none
  let c ← RegExpMatchSlots.parse ts
  return RegExpMatchSlots.check c

theorem wrong_end : checked r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;assert.compareArray(ps[1],[1,3]);"# = some false := by kernel_rfl
theorem wrong_flags : checked r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;verifyProperty(ps,"1",{writable:false,configurable:true,enumerable:true});"# = some false := by kernel_rfl
theorem removed_twice : checked r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;verifyProperty(ps,"1",{writable:true,configurable:true,enumerable:true});verifyProperty(ps,"1",{writable:true,configurable:true,enumerable:true});"# = some false := by kernel_rfl
theorem unmatched_value : checked r#"let src="abcz";let res=/a(b)c/d.exec(src);let ps=res.indices;verifyProperty(ps,"0",{value:undefined,writable:true,configurable:true,enumerable:true});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpMatchSlots.Wrong.wrong_end
#print axioms JsProof.Test262.RegExpMatchSlots.Wrong.wrong_flags
#print axioms JsProof.Test262.RegExpMatchSlots.Wrong.removed_twice
#print axioms JsProof.Test262.RegExpMatchSlots.Wrong.unmatched_value

end JsProof.Test262.RegExpMatchSlots.Wrong
