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

theorem direct_first : checked r#"Object.defineProperty(Number.prototype,Symbol.split,{get:function(){throw new Test262Error('unexpected hook');},});var x=-0;const text='0a0'.replace(x,'#');assert.sameValue(text,'#a0');"# = some true := by kernel_rfl

theorem direct_all : checked r#"Object.defineProperty(Boolean.prototype,Symbol.split,{get:function(){throw new Test262Error('unexpected hook');},});var x=true;const text='true!true'.replaceAll(x,'Z');assert.sameValue(text,'Z!Z');"# = some true := by kernel_rfl

theorem direct_search : checked r#"Object.defineProperty(String.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x='ab';const ix='XYab'.search(x);assert.sameValue(ix,2);"# = some true := by kernel_rfl

theorem direct_wrong : checked r#"Object.defineProperty(Number.prototype,Symbol.match,{get:function(){throw new Test262Error('unexpected hook');},});var x=-0;const text='0a0'.replace(x,'#');assert.sameValue(text,'#a#');"# = some false := by kernel_rfl

end JsProof.Test262.StringProtocolUnrelated.Controls

#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.direct_first
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.direct_all
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.direct_search
#print axioms JsProof.Test262.StringProtocolUnrelated.Controls.direct_wrong
