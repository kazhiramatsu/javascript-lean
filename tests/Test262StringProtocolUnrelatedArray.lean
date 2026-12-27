import Test262StringProtocolUnrelated
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringProtocolUnrelated.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem array_boolean : checked r#"Object.defineProperty(Boolean.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=false;const hits='BfalseDfalse'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'BfalseDfalse');assert.compareArray(seq[0],['false']);assert.sameValue(seq[1].index,7);assert.sameValue(seq[1].input,'BfalseDfalse');assert.compareArray(seq[1],['false']);assert.sameValue(seq.length,2);"# = some true := by kernel_rfl

theorem array_offset : checked r#"Object.defineProperty(Boolean.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=false;const hits='BfalseDfalse'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'BfalseDfalse');assert.compareArray(seq[0],['false']);assert.sameValue(seq[1].index,6);assert.sameValue(seq[1].input,'BfalseDfalse');assert.compareArray(seq[1],['false']);assert.sameValue(seq.length,2);"# = some false := by kernel_rfl

theorem array_subject : checked r#"Object.defineProperty(Boolean.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=false;const hits='BfalseDfalse'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'Bfalse');assert.compareArray(seq[0],['false']);assert.sameValue(seq[1].index,7);assert.sameValue(seq[1].input,'BfalseDfalse');assert.compareArray(seq[1],['false']);assert.sameValue(seq.length,2);"# = some false := by kernel_rfl

theorem array_single : checked r#"Object.defineProperty(BigInt.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=7n;const found='7q7'.match(x);assert.sameValue(found.index,0);assert.sameValue(found.input,'7q7');assert.compareArray(found,['7']);"# = some true := by kernel_rfl

theorem array_iterated : checked r#"Object.defineProperty(String.prototype,Symbol.search,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,3);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,2);"# = some true := by kernel_rfl

theorem array_pair : checked r#"Object.defineProperty(String.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';assert.compareArray(',t,'.split(x),['','t','']);assert.compareArray(',t,'.split(x,1),['']);"# = some true := by kernel_rfl

theorem array_input : checked r#"Object.defineProperty(BigInt.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=7n;const found='7q7'.match(x);assert.sameValue(found.index,0);assert.sameValue(found.input,'7');assert.compareArray(found,['7']);"# = some false := by kernel_rfl

theorem array_length : checked r#"Object.defineProperty(String.prototype,Symbol.search,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,3);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,1);"# = some false := by kernel_rfl

theorem array_late : checked r#"Object.defineProperty(String.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';assert.compareArray(',t,'.split(x),['','t','']);assert.compareArray(',t,'.split(x,1),['','t']);"# = some false := by kernel_rfl

end JsProof.Test262.StringProtocolUnrelated.Controls

#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_boolean
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_offset
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_subject
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_single
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_iterated
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_pair
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_input
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_length
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.array_late
