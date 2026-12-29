import Test262ErrorReceiverBag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorReceiverBag.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ErrorReceiverBag.lexAll s | none
  let c ← ErrorReceiverBag.parse ts
  return ErrorReceiverBag.check c

theorem actual_error : checked r#"var out={}; var container=new Error("fixture"); var data={value:24}; container.description=data; container.message=data; container.name=data; var ran=false; Object.defineProperty(container,"attr",{get:function(){ran=this instanceof Error; return {};},enumerable:true}); Object.defineProperties(out,container); assert(ran);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ErrorReceiverBag.Ordinary.actual_error

end JsProof.Test262.ErrorReceiverBag.Ordinary
