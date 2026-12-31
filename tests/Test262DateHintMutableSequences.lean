import Test262DateHintMutable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateHintMutable.Sequences

private def checked (s : String) : Option Bool := do
  let .ok ts := DateHintMutable.lexAll s | none
  let c ← DateHintMutable.parse ts
  return DateHintMutable.check c

theorem changes : checked r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.throws(TypeError,()=>toPrimitive.call(obj));assert.sameValue(toPrimitive.call(obj,"number"),91);var dateobj=new Date();Date.prototype.toString={};Date.prototype.valueOf=function(){return "ready";};assert.sameValue(dateobj[Symbol.toPrimitive]("string"),"ready");Date.prototype.valueOf="off";assert.throws(TypeError,()=>dateobj[Symbol.toPrimitive]("number"));assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = some true := by kernel_rfl

theorem wrong_default : checked r#"var toPrimitive=Date.prototype[Symbol.toPrimitive];assert.throws(TypeError,()=>toPrimitive.call(45,"number"));var obj={toString(){return "plain";},valueOf(){return 91;}};assert.sameValue(toPrimitive.call(obj,"string"),"plain");var dateobj=new Date();Date.prototype.toString=function(){assert.sameValue(this,dateobj);return 27;};assert.sameValue(dateobj==28,true);assert.sameValue(toPrimitive.name,"[Symbol.toPrimitive]");var desc=Object.getOwnPropertyDescriptor(Date.prototype,Symbol.toPrimitive);assert.sameValue(desc.configurable,true);assert.sameValue(desc.enumerable,false);assert.sameValue(desc.writable,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateHintMutable.Sequences.changes
#print axioms JsProof.Test262.DateHintMutable.Sequences.wrong_default

end JsProof.Test262.DateHintMutable.Sequences
