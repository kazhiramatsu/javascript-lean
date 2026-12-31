import Test262DateHintMutable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHintMutable.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateHintMutable.lexAll s | none
  let c ← DateHintMutable.parse ts
  return DateHintMutable.check c

theorem receiver : checked r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.sameValue(toPrimitive.call(obj,"string"),"plain");var dateobj=new Date();Date.prototype.toString=function(){assert.sameValue(this,dateobj);return 27;};assert.sameValue(dateobj==27,true);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = some true := by kernel_rfl
theorem noncoercing : checked r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.throws(TypeError,()=>toPrimitive.call(obj,{toString(){throw "bad";}}));assert.throws(TypeError,()=>toPrimitive.call(obj,["string"]));var dateobj=new Date();Date.prototype.valueOf="nil";Date.prototype.toString=function(){return 78;};assert.sameValue(dateobj[Symbol.toPrimitive]("number"),78);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateHintMutable.Ordinary.receiver
#print axioms JsProof.Test262.DateHintMutable.Ordinary.noncoercing

end JsProof.Test262.DateHintMutable.Ordinary
