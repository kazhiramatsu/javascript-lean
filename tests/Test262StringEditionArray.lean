import Test262StringEdition
import Test262Reflexivity

/-! Synthetic two-edition diagnostics. A true result means both outcomes are established. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringEdition.Controls

private def diagnosed (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem array_single : diagnosed r#"Object.defineProperty(BigInt.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=7n;const found='7q7'.match(x);assert.sameValue(found.index,0);assert.sameValue(found.input,'7q7');assert.compareArray(found,['7']);"# = some true := by kernel_rfl

theorem array_iterated : diagnosed r#"Object.defineProperty(String.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,3);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,2);"# = some true := by kernel_rfl

theorem array_pair : diagnosed r#"Object.defineProperty(String.prototype,Symbol.split,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';assert.compareArray(',t,'.split(x),['','t','']);assert.compareArray(',t,'.split(x,1),['']);"# = some true := by kernel_rfl

theorem array_input : diagnosed r#"Object.defineProperty(BigInt.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=7n;const found='7q7'.match(x);assert.sameValue(found.index,0);assert.sameValue(found.input,'7');assert.compareArray(found,['7']);"# = some false := by kernel_rfl

theorem array_length : diagnosed r#"Object.defineProperty(String.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,3);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,1);"# = some false := by kernel_rfl

theorem array_late : diagnosed r#"Object.defineProperty(String.prototype,Symbol.split,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';assert.compareArray(',t,'.split(x),['','t','']);assert.compareArray(',t,'.split(x,1),['','t']);"# = some false := by kernel_rfl

theorem array_missing : diagnosed r#"Object.defineProperty(String.prototype,Symbol.matchAll,{get:function(){throw new Test262Error('unexpected hook');},});var x=',';const hits='B,C,D'.matchAll(x);const seq=Array.from(hits);assert.sameValue(seq[0].index,1);assert.sameValue(seq[0].input,'B,C,D');assert.compareArray(seq[0],[',']);assert.sameValue(seq[1].index,4);assert.sameValue(seq[1].input,'B,C,D');assert.compareArray(seq[1],[',']);assert.sameValue(seq.length,2);"# = some false := by kernel_rfl

end JsProof.Test262.StringEdition.Controls

#print axioms JsProof.Test262.StringEdition.Controls.array_single
#print axioms JsProof.Test262.StringEdition.Controls.array_iterated
#print axioms JsProof.Test262.StringEdition.Controls.array_pair
#print axioms JsProof.Test262.StringEdition.Controls.array_input
#print axioms JsProof.Test262.StringEdition.Controls.array_length
#print axioms JsProof.Test262.StringEdition.Controls.array_late
#print axioms JsProof.Test262.StringEdition.Controls.array_missing
