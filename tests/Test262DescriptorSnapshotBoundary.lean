import Test262DescriptorSnapshot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorSnapshot.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorSnapshot.parse ts).isSome

theorem excluded_throw_gap : admitted r#"var pool=[];pool.mark=1;Object.defineProperties(pool,{"2":{set:function(arg){pool.mark=arg;},get:function(){return pool.mark;}}});if(!Object.prototype.hasOwnProperty.call(pool,"2")){throw
new Test262Error("absent");}pool[2]=4;verifyEqualTo(pool,2,4);verifyProperty(pool,"2",{configurable:false});"# = false := by kernel_rfl
theorem excluded_same_line : admitted r#"var vals=[1,2,3];Object.defineProperty(vals,"length",{value:2,writable:false});assert(!vals.hasOwnProperty("2")) verifyProperty(vals,"length",{value:2,writable:false});"# = false := by kernel_rfl
theorem excluded_method : admitted r#"var pool=[];pool.mark=1;Object.defineProperties(pool,{"2":{set:function(arg){pool.mark=arg;},get:function(){return pool.mark;}}});if(!Object.prototype.propertyIsEnumerable.call(pool,"2")){throw new Test262Error("absent");}pool[2]=4;verifyEqualTo(pool,2,4);verifyProperty(pool,"2",{configurable:false});"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"var item={};function readBit(){return true;}Object.defineProperty(item,"__proto__",{get:readBit,set:undefined});Object.defineProperties(item,{__proto__:{set:undefined}});verifyProperty(item,"__proto__",{configurable:false});"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var seq=[];function save(y){seq.probe=y;}Object.defineProperty(seq,"3",{set:save});try{Object.defineProperty(seq,"3",{value:0});throw new Test262Error("missing error");}catch(err){verifyWritable(seq,"3","probe");if(!(err instanceof TypeError)){throw new Test262Error("type="+err);}}verifyProperty(seq,"3",{configurable:false});more();"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorSnapshot.Boundary.excluded_throw_gap
#print axioms JsProof.Test262.DescriptorSnapshot.Boundary.excluded_same_line
#print axioms JsProof.Test262.DescriptorSnapshot.Boundary.excluded_method
#print axioms JsProof.Test262.DescriptorSnapshot.Boundary.excluded_reserved
#print axioms JsProof.Test262.DescriptorSnapshot.Boundary.excluded_tail
end JsProof.Test262.DescriptorSnapshot.Boundary
