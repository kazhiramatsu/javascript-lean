import Test262ErrorReceiverBag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorReceiverBag.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ErrorReceiverBag.lexAll s | none
  let c ← ErrorReceiverBag.parse ts
  return ErrorReceiverBag.check c

theorem wrong_receiver : checked r#"var out={}; var container=new Error("fixture"); var data={value:24}; container.description=data; container.message=data; container.name=data; var ran=false; Object.defineProperty(container,"attr",{get:function(){ran=this instanceof Error; return {};},enumerable:true}); Object.defineProperties(out,container); assert(!ran);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ErrorReceiverBag.Wrong.wrong_receiver

end JsProof.Test262.ErrorReceiverBag.Wrong
