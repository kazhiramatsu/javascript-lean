import Test262DateHintMutable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHintMutable.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateHintMutable.lexAll s | return false
  return (DateHintMutable.parse ts).isSome

theorem excluded_split_arrow : admitted r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()
=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.sameValue(toPrimitive.call(obj,"string"),"plain");var dateobj=new Date();Date.prototype.toString=function(){assert.sameValue(this,dateobj);return 27;};assert.sameValue(dateobj==27,true);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = false := by kernel_rfl
theorem excluded_split_return : admitted r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.sameValue(toPrimitive.call(obj,"string"),"plain");var dateobj=new Date();Date.prototype.toString=function(){assert.sameValue(this,dateobj);return
27;};assert.sameValue(dateobj==27,true);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = false := by kernel_rfl
theorem excluded_split_throw : admitted r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.throws(TypeError,()=>toPrimitive.call(obj,{toString(){throw
"bad";}}));assert.throws(TypeError,()=>toPrimitive.call(obj,["string"]));var dateobj=new Date();Date.prototype.valueOf="nil";Date.prototype.toString=function(){return 78;};assert.sameValue(dateobj[Symbol.toPrimitive]("number"),78);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.sameValue(toPrimitive.call(obj,"string"),"plain");var dateobj=new Date();Date.prototype.toString=function(){assert.sameValue(this,obj);return 27;};assert.sameValue(dateobj==27,true);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = false := by kernel_rfl
theorem excluded_wrong_symbol : admitted r#"var toPrimitive=Date.prototype[Symbol.iterator];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.sameValue(toPrimitive.call(obj,"string"),"plain");var dateobj=new Date();Date.prototype.toString=function(){assert.sameValue(this,dateobj);return 27;};assert.sameValue(dateobj==27,true);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = false := by kernel_rfl
theorem excluded_unknown_method : admitted r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.throws(TypeError,()=>toPrimitive.call(obj));assert.sameValue(toPrimitive.call(obj,"number"),91);var dateobj=new Date();Date.prototype.toString={};Date.prototype.hasOwnProperty=function(){return "ready";};assert.sameValue(dateobj[Symbol.toPrimitive]("string"),"ready");Date.prototype.valueOf="off";assert.throws(TypeError,()=>dateobj[Symbol.toPrimitive]("number"));assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.sameValue(toPrimitive.call(obj,"string"),"plain");var dateobj=new Date();Date.prototype.toString=function(){assert.sameValue(this,dateobj);return 27;};assert.sameValue(dateobj==27,true);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);assert(false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateHintMutable.Boundary.excluded_split_arrow
#print axioms JsProof.Test262.DateHintMutable.Boundary.excluded_split_return
#print axioms JsProof.Test262.DateHintMutable.Boundary.excluded_split_throw
#print axioms JsProof.Test262.DateHintMutable.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.DateHintMutable.Boundary.excluded_wrong_symbol
#print axioms JsProof.Test262.DateHintMutable.Boundary.excluded_unknown_method
#print axioms JsProof.Test262.DateHintMutable.Boundary.excluded_trailing

end JsProof.Test262.DateHintMutable.Boundary
