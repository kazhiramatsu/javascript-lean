import Test262StringEdition
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringEdition.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reference : accepted "Object.defineProperty(Number.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=-0;const text='0a0'.replace(y,'#');assert.sameValue(text,'#a0');" = false := by kernel_rfl

theorem shadow : accepted "Object.defineProperty(Number.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var Object=-0;const text='0a0'.replace(Object,'#');assert.sameValue(text,'#a0');" = false := by kernel_rfl

theorem setter : accepted "Object.defineProperty(Boolean.prototype,Symbol.replace,{set:function(){throw new Test262Error('unexpected hook');},});var x=true;const text='true!true'.replaceAll(x,'Z');assert.sameValue(text,'Z!Z');" = false := by kernel_rfl

theorem nonthrowing : accepted "Object.defineProperty(String.prototype,Symbol.search,{get:function(){return new Test262Error('unexpected hook');},});var x='ab';const ix='XYab'.search(x);assert.sameValue(ix,2);" = false := by kernel_rfl

theorem symbol : accepted "Object.defineProperty(Boolean.prototype,Symbol.absent,{get:function(){throw new Test262Error('unexpected hook');},});var x=true;const text='true!true'.replaceAll(x,'Z');assert.sameValue(text,'Z!Z');" = false := by kernel_rfl

theorem different_error : accepted "Object.defineProperty(BigInt.prototype,Symbol.match,{get:function(){throw new TypeError('unexpected hook');},});var x=7n;const found='7q7'.match(x);assert.sameValue(found.index,0);assert.sameValue(found.input,'7q7');assert.compareArray(found,['7']);" = false := by kernel_rfl

theorem method : accepted "Object.defineProperty(String.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const seq=Array.of(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,3);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,2);" = false := by kernel_rfl

theorem wrong_index : accepted "Object.defineProperty(String.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,3);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,2);" = false := by kernel_rfl

theorem duplicate_name : accepted "Object.defineProperty(String.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const hits=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,3);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,2);" = false := by kernel_rfl

theorem dropped_result : accepted "Object.defineProperty(String.prototype,Symbol.split,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';assert.compareArray(',t,'.split(x),['','t','']);assert.compareArray(',t,'.split(x,1),['']);more();" = false := by kernel_rfl

end JsProof.Test262.StringEdition.Boundary

#print axioms JsProof.Test262.StringEdition.Boundary.reference
#print axioms JsProof.Test262.StringEdition.Boundary.shadow
#print axioms JsProof.Test262.StringEdition.Boundary.setter
#print axioms JsProof.Test262.StringEdition.Boundary.nonthrowing
#print axioms JsProof.Test262.StringEdition.Boundary.symbol
#print axioms JsProof.Test262.StringEdition.Boundary.different_error
#print axioms JsProof.Test262.StringEdition.Boundary.method
#print axioms JsProof.Test262.StringEdition.Boundary.wrong_index
#print axioms JsProof.Test262.StringEdition.Boundary.duplicate_name
#print axioms JsProof.Test262.StringEdition.Boundary.dropped_result
