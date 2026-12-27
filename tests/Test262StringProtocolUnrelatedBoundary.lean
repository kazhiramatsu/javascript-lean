import Test262StringProtocolUnrelated
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringProtocolUnrelated.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reference : accepted "Object.defineProperty(Number.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=-0;const text='0a0'.replace(y,'#');assert.sameValue(text,'#a0');" = false := by kernel_rfl

theorem shadow : accepted "Object.defineProperty(Number.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var Object=-0;const text='0a0'.replace(Object,'#');assert.sameValue(text,'#a0');" = false := by kernel_rfl

theorem setter : accepted "Object.defineProperty(Boolean.prototype,Symbol.replace,{set:function(){throw new Test262Error('unexpected hook');},});var x=true;const text='true!true'.replaceAll(x,'Z');assert.sameValue(text,'Z!Z');" = false := by kernel_rfl

theorem indices : accepted "Object.defineProperty(Boolean.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=false;const hits='BfalseDfalse'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'BfalseDfalse');assert.compareArray(seq[0],['false']);assert.sameValue(seq[0].index,7);assert.sameValue(seq[1].input,'BfalseDfalse');assert.compareArray(seq[1],['false']);assert.sameValue(seq.length,2);" = false := by kernel_rfl

theorem iterator : accepted "Object.defineProperty(Boolean.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=false;const hits='BfalseDfalse'.matchAll(x);const seq=Array.from(x);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'BfalseDfalse');assert.compareArray(seq[0],['false']);assert.sameValue(seq[1].index,7);assert.sameValue(seq[1].input,'BfalseDfalse');assert.compareArray(seq[1],['false']);assert.sameValue(seq.length,2);" = false := by kernel_rfl

theorem extra : accepted "Object.defineProperty(Boolean.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=false;const hits='BfalseDfalse'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'BfalseDfalse');assert.compareArray(seq[0],['false']);assert.sameValue(seq[1].index,7);assert.sameValue(seq[1].input,'BfalseDfalse');assert.compareArray(seq[1],['false']);assert.sameValue(seq.length,2);hits.next();" = false := by kernel_rfl

end JsProof.Test262.StringProtocolUnrelated.Boundary

#print axioms JsProof.Test262.StringProtocolUnrelated.Boundary.reference
#print axioms JsProof.Test262.StringProtocolUnrelated.Boundary.shadow
#print axioms JsProof.Test262.StringProtocolUnrelated.Boundary.setter
#print axioms JsProof.Test262.StringProtocolUnrelated.Boundary.indices
#print axioms JsProof.Test262.StringProtocolUnrelated.Boundary.iterator
#print axioms JsProof.Test262.StringProtocolUnrelated.Boundary.extra
