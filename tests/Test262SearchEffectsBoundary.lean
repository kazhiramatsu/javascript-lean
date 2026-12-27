import Test262SearchEffects
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SearchEffects.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem returnLF : accepted "var a={valueOf:function(){return\n1;}};" = false := by kernel_rfl

theorem returnCR : accepted "var a={valueOf:function(){return\r1;}};" = false := by kernel_rfl

theorem returnCRLF : accepted "var a={valueOf:function(){return\r\n1;}};" = false := by kernel_rfl

theorem returnGap : accepted "var a={valueOf:function(){return /*\n*/1;}};" = false := by kernel_rfl

theorem throwLF : accepted "var a={valueOf:function(){throw\nnew Error();}};" = false := by kernel_rfl

theorem postGap : accepted "var a={valueOf:function(){calls\n++;}};" = false := by kernel_rfl

theorem arrow : accepted "var a={valueOf:function(){calls=>;}};" = false := by kernel_rfl

theorem badSetter : accepted "Object.defineProperty(Array.prototype,'0',{set:function(x){}});" = false := by kernel_rfl

theorem badParam : accepted "var a={valueOf:function(x){return x;}};" = false := by kernel_rfl

theorem doubleGetter : accepted "Object.defineProperty(a,'0',{get:function(){},get:function(){}});" = false := by kernel_rfl

theorem badDescriptor : accepted "Object.defineProperty(a,'0',{value:1,set:function(){}});" = false := by kernel_rfl

theorem shadowIntrinsic : accepted "var Array = [];" = false := by kernel_rfl

theorem shadowFunction : accepted "var Con=function(){return {};};Con.prototype=proto;" = false := by kernel_rfl

theorem modifiedProto : accepted "Object.prototype.valueOf=4;" = false := by kernel_rfl

theorem magic : accepted "var obj={__proto__:proto};" = false := by kernel_rfl

theorem duplicateMember : accepted "var a={valueOf:function(){return 1;},valueOf:function(){return 2;}};" = false := by kernel_rfl

theorem arrowMember : accepted "var a={valueOf:()=>1};" = false := by kernel_rfl

theorem callHook : accepted "var a={valueOf:function(){return f();}};" = false := by kernel_rfl

theorem nestedMutation : accepted "var a={valueOf:function(){a.toString=function(){};return {};}};" = false := by kernel_rfl

theorem symbolHook : accepted "var a={[Symbol.toPrimitive]:function(){return 1;}};" = false := by kernel_rfl

theorem badEnd : accepted "var a={valueOf:function(){return 1;}}; ignored();" = false := by kernel_rfl

end JsProof.Test262.SearchEffects.Boundary

#print axioms JsProof.Test262.SearchEffects.Boundary.returnLF
#print axioms JsProof.Test262.SearchEffects.Boundary.returnCR
#print axioms JsProof.Test262.SearchEffects.Boundary.returnCRLF
#print axioms JsProof.Test262.SearchEffects.Boundary.returnGap
#print axioms JsProof.Test262.SearchEffects.Boundary.throwLF
#print axioms JsProof.Test262.SearchEffects.Boundary.postGap
#print axioms JsProof.Test262.SearchEffects.Boundary.arrow
#print axioms JsProof.Test262.SearchEffects.Boundary.badSetter
#print axioms JsProof.Test262.SearchEffects.Boundary.badParam
#print axioms JsProof.Test262.SearchEffects.Boundary.doubleGetter
#print axioms JsProof.Test262.SearchEffects.Boundary.badDescriptor
#print axioms JsProof.Test262.SearchEffects.Boundary.shadowIntrinsic
#print axioms JsProof.Test262.SearchEffects.Boundary.shadowFunction
#print axioms JsProof.Test262.SearchEffects.Boundary.modifiedProto
#print axioms JsProof.Test262.SearchEffects.Boundary.magic
#print axioms JsProof.Test262.SearchEffects.Boundary.duplicateMember
#print axioms JsProof.Test262.SearchEffects.Boundary.arrowMember
#print axioms JsProof.Test262.SearchEffects.Boundary.callHook
#print axioms JsProof.Test262.SearchEffects.Boundary.nestedMutation
#print axioms JsProof.Test262.SearchEffects.Boundary.symbolHook
#print axioms JsProof.Test262.SearchEffects.Boundary.badEnd
