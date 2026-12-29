import Test262DateAppearance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateAppearance.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateAppearance.lexAll s | none
  let c ← DateAppearance.parse ts
  return DateAppearance.check c

theorem wrong_type : checked r#"var x=new Date(2001,11); assert.sameValue(typeof x,"function");"# = some false := by kernel_rfl
theorem wrong_tag : checked r#"var t=new Date(2010,3);assert.sameValue(Object.prototype.toString.call(t),"[object Object]");"# = some false := by kernel_rfl
theorem wrong_parent : checked r#"var x=new Date(2001,11); assert(!Date.prototype.isPrototypeOf(x));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateAppearance.Wrong.wrong_type
#print axioms JsProof.Test262.DateAppearance.Wrong.wrong_tag
#print axioms JsProof.Test262.DateAppearance.Wrong.wrong_parent

end JsProof.Test262.DateAppearance.Wrong
