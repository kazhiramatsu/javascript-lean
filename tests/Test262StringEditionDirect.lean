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

theorem direct_first : diagnosed r#"Object.defineProperty(Number.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=-0;const text='0a0'.replace(x,'#');assert.sameValue(text,'#a0');"# = some true := by kernel_rfl

theorem direct_all : diagnosed r#"Object.defineProperty(Boolean.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=true;const text='true!true'.replaceAll(x,'Z');assert.sameValue(text,'Z!Z');"# = some true := by kernel_rfl

theorem direct_search : diagnosed r#"Object.defineProperty(String.prototype,Symbol.search,{get:function(){throw new Test262Error('unexpected hook');},});var x='ab';const ix='XYab'.search(x);assert.sameValue(ix,2);"# = some true := by kernel_rfl

theorem direct_wrong_hook : diagnosed r#"Object.defineProperty(Boolean.prototype,Symbol.search,{get:function(){throw new Test262Error('unexpected hook');},});var x=true;const text='true!true'.replaceAll(x,'Z');assert.sameValue(text,'Z!Z');"# = some false := by kernel_rfl

theorem direct_wrong_proto : diagnosed r#"Object.defineProperty(String.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=-0;const text='0a0'.replace(x,'#');assert.sameValue(text,'#a0');"# = some false := by kernel_rfl

theorem direct_wrong_result : diagnosed r#"Object.defineProperty(Number.prototype,Symbol.replace,{get:function(){throw new Test262Error('unexpected hook');},});var x=-0;const text='0a0'.replace(x,'#');assert.sameValue(text,'#a#');"# = some false := by kernel_rfl

theorem direct_quantifier : diagnosed r#"Object.defineProperty(String.prototype,Symbol.search,{get:function(){throw new Test262Error('unexpected hook');},});var x='a+';const ix='XYab'.search(x);assert.sameValue(ix,2);"# = some false := by kernel_rfl

end JsProof.Test262.StringEdition.Controls

#print axioms JsProof.Test262.StringEdition.Controls.direct_first
#print axioms JsProof.Test262.StringEdition.Controls.direct_all
#print axioms JsProof.Test262.StringEdition.Controls.direct_search
#print axioms JsProof.Test262.StringEdition.Controls.direct_wrong_hook
#print axioms JsProof.Test262.StringEdition.Controls.direct_wrong_proto
#print axioms JsProof.Test262.StringEdition.Controls.direct_wrong_result
#print axioms JsProof.Test262.StringEdition.Controls.direct_quantifier
