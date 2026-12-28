import Test262DescriptorSnapshot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorSnapshot.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorSnapshot.parse ts
  return DescriptorSnapshot.check m helper p

theorem wrong_fresh_value : checked .both true r#"var box=(function(){return arguments;}());var read=function(){return 11;};Object.defineProperty(box,"x",{get:read,configurable:true});var prev=Object.getOwnPropertyDescriptor(box,"x");Object.defineProperty(box,"x",{value:7});var next=Object.getOwnPropertyDescriptor(box,"x");if(!prev.hasOwnProperty("get")){throw new Test262Error("missing");}if(typeof next.set!=="undefined"){throw new Test262Error("set="+typeof next.set);}verifyNotWritable(box,"x");verifyProperty(box,"x",{value:8,enumerable:false,configurable:true});"# = some false := by kernel_rfl
theorem wrong_borrowed : checked .both true r#"var pool=[];pool.mark=1;Object.defineProperties(pool,{"2":{set:function(arg){pool.mark=arg;},get:function(){return pool.mark;}}});if(!Object.prototype.hasOwnProperty.call(pool,"2")){throw new Test262Error("absent");}pool[2]=4;verifyEqualTo(pool,2,1);verifyProperty(pool,"2",{configurable:false});"# = some false := by kernel_rfl
theorem wrong_length : checked .both true r#"var vals=[1,2,3];Object.defineProperty(vals,"length",{value:2,writable:false});assert(!vals.hasOwnProperty("2"))
verifyProperty(vals,"length",{value:3,writable:false});"# = some false := by kernel_rfl
theorem wrong_flag : checked .both true r#"var item={};function readBit(){return true;}Object.defineProperty(item,"seen",{get:readBit,set:undefined});Object.defineProperties(item,{seen:{set:undefined}});verifyProperty(item,"seen",{configurable:true});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorSnapshot.Wrong.wrong_fresh_value
#print axioms JsProof.Test262.DescriptorSnapshot.Wrong.wrong_borrowed
#print axioms JsProof.Test262.DescriptorSnapshot.Wrong.wrong_length
#print axioms JsProof.Test262.DescriptorSnapshot.Wrong.wrong_flag
end JsProof.Test262.DescriptorSnapshot.Wrong
