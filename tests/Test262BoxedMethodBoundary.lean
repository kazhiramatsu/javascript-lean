import Test262BoxedMethod
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.BoxedMethod.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem property : accepted "var s=new Boolean();s.__proto__=Number.prototype.valueOf;assert.throws(TypeError,()=>{s.__proto__();});" = false := by kernel_rfl

theorem length : accepted "var s=new String();s.length=Number.prototype.valueOf;assert.throws(TypeError,()=>{s.length();});" = false := by kernel_rfl

theorem shadow : accepted "assert.throws(TypeError,()=>{var Number=new Object();Number.valueOf=Number.prototype.valueOf;Number.valueOf();});" = false := by kernel_rfl

theorem different : accepted "assert.throws(TypeError,()=>{var a=new Number();b.valueOf=Boolean.prototype.valueOf;a.valueOf();});" = false := by kernel_rfl

theorem method : accepted "assert.throws(TypeError,()=>{var a=new Number();a.valueOf=Boolean.prototype.valueOf;a.toString();});" = false := by kernel_rfl

theorem radix : accepted "assert.sameValue(new Number(5).toString(2),'101');" = false := by kernel_rfl

theorem coercion : accepted "assert.sameValue(new Number('1').valueOf(),1);" = false := by kernel_rfl

theorem duplicate : accepted "var s=new Date(0);Object.defineProperty(s,'valueOf',{value:Number.prototype.valueOf,value:Date.prototype.valueOf});assert.throws(TypeError,()=>{s.valueOf();});" = false := by kernel_rfl

theorem throwNewline : accepted "try{var t=new Number();t.valueOf=Boolean.prototype.valueOf;t.valueOf();throw\nnew Test262Error();}catch(e){assert(e instanceof TypeError);}" = false := by kernel_rfl

theorem arrowNewline : accepted "assert.throws(TypeError,()\n=>{var a=new String();a.valueOf=Boolean.prototype.valueOf;a.valueOf();});" = false := by kernel_rfl

theorem catchName : accepted "try{var t=new Boolean();t.valueOf=Number.prototype.valueOf;t.valueOf();throw new Test262Error();}catch(e){assert(q instanceof TypeError);}" = false := by kernel_rfl

theorem tail : accepted "assert.sameValue(new Boolean().valueOf(),false);unknown();" = false := by kernel_rfl

end JsProof.Test262.BoxedMethod.Boundary

#print axioms JsProof.Test262.BoxedMethod.Boundary.property
#print axioms JsProof.Test262.BoxedMethod.Boundary.length
#print axioms JsProof.Test262.BoxedMethod.Boundary.shadow
#print axioms JsProof.Test262.BoxedMethod.Boundary.different
#print axioms JsProof.Test262.BoxedMethod.Boundary.method
#print axioms JsProof.Test262.BoxedMethod.Boundary.radix
#print axioms JsProof.Test262.BoxedMethod.Boundary.coercion
#print axioms JsProof.Test262.BoxedMethod.Boundary.duplicate
#print axioms JsProof.Test262.BoxedMethod.Boundary.throwNewline
#print axioms JsProof.Test262.BoxedMethod.Boundary.arrowNewline
#print axioms JsProof.Test262.BoxedMethod.Boundary.catchName
#print axioms JsProof.Test262.BoxedMethod.Boundary.tail
