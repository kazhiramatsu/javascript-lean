import Test262PrototypeChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChain.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (PrototypeChain.parse ts).isSome

theorem excluded_stamp_read : admitted r#"var a={}; var b=Object.create(a); var when=new Date('2020'); assert.sameValue(when.name,undefined);"# = false := by kernel_rfl
theorem excluded_stamp_parent : admitted r#"var when=new Date('2020'); var b=Object.create(when); assert(true);"# = false := by kernel_rfl
theorem excluded_stamp_compare : admitted r#"var when=new Date('2020'); var b=Object.create({}); assert.sameValue(when.valueOf(),1);"# = false := by kernel_rfl
theorem excluded_stamp_loop : admitted r#"var a={}; var b=Object.create(a); var when=new Date('2020'); var done=false; for(var k in when){if(k==='a'){done=true;}} assert(true);"# = false := by kernel_rfl
theorem excluded_for_mutation : admitted r#"var base={}; var leaf=Object.create(base); for(var k in leaf){if(k==='a'){base.a=true;}} assert(true);"# = false := by kernel_rfl
theorem excluded_marker_capture : admitted r#"var base={}; var leaf=Object.create(base); for(var k in leaf){if(k==='a'){k=true;}} assert(true);"# = false := by kernel_rfl
theorem excluded_method_shadow : admitted r#"var a={}; var b=Object.create(a); Object.defineProperty(a,'hasOwnProperty',{value:true}); assert(true);"# = false := by kernel_rfl
theorem excluded_private_name : admitted r#"var a={}; var b=Object.create(a); var InternalOwnFlag=true; assert(InternalOwnFlag);"# = false := by kernel_rfl
theorem excluded_wrong_catch : admitted r#"var a={}; var b=Object.create(a); try{b.p=1;}catch(e){assert(e instanceof RangeError);} assert(true);"# = false := by kernel_rfl
theorem excluded_disconnected : admitted r#"var a={}; var b={}; Object.defineProperty(a,'item',{value:1}); assert(true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_stamp_read
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_stamp_parent
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_stamp_compare
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_stamp_loop
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_for_mutation
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_marker_capture
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_method_shadow
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_private_name
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_wrong_catch
#print axioms JsProof.Test262.PrototypeChain.Boundary.excluded_disconnected
end JsProof.Test262.PrototypeChain.Boundary
