import Test262ErrorReceiverBag
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ErrorReceiverBag.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ErrorReceiverBag.lexAll s | return false
  return (ErrorReceiverBag.parse ts).isSome

theorem excluded_stack_shadow : admitted r#"var out={}; var container=new Error("fixture"); var data={value:24}; container.description=data; container.message=data; container.name=data; var ran=false; Object.defineProperty(container,"stack",{get:function(){ran=this instanceof Error; return {};},enumerable:true}); Object.defineProperties(out,container); assert(ran);"# = false := by kernel_rfl
theorem excluded_early_return : admitted r#"var out={}; var container=new Error("fixture"); var data={value:24}; container.description=data; container.message=data; container.name=data; var ran=false; Object.defineProperty(container,"attr",{get:function(){ran=this instanceof Error; return
{};},enumerable:true}); Object.defineProperties(out,container); assert(ran);"# = false := by kernel_rfl
theorem excluded_aliased_target : admitted r#"var out={}; var container=new Error("fixture"); var data={value:24}; container.description=data; container.message=data; container.name=data; var ran=false; Object.defineProperty(container,"attr",{get:function(){ran=this instanceof Error; return {};},enumerable:true}); Object.defineProperties(data,container); assert(ran);"# = false := by kernel_rfl
theorem excluded_different_ctor : admitted r#"var out={}; var container=new Error("fixture"); var data={value:24}; container.description=data; container.message=data; container.name=data; var ran=false; Object.defineProperty(container,"attr",{get:function(){ran=this instanceof Object; return {};},enumerable:true}); Object.defineProperties(out,container); assert(ran);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ErrorReceiverBag.Boundary.excluded_stack_shadow
#print axioms JsProof.Test262.ErrorReceiverBag.Boundary.excluded_early_return
#print axioms JsProof.Test262.ErrorReceiverBag.Boundary.excluded_aliased_target
#print axioms JsProof.Test262.ErrorReceiverBag.Boundary.excluded_different_ctor

end JsProof.Test262.ErrorReceiverBag.Boundary
