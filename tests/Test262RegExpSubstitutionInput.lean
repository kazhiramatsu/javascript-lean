import Test262RegExpSubstitution
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSubstitution.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem input_first : checked r#"var part={valueOf:function(){throw new Test262Error('order');},toString:function(){return 'pq';}};assert.sameValue(/q/[Symbol.replace](part,'8'),'p8');"# = some true := by kernel_rfl

theorem input_second : checked r#"var part={valueOf:function(){throw new Test262Error('order');},toString:function(){return 'pq';}};assert.sameValue(/q/[Symbol.replace]('aqa',part),'apqa');"# = some true := by kernel_rfl

theorem input_before : checked r#"var part={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){/v/[Symbol.replace](part,Symbol.match);});"# = some true := by kernel_rfl

theorem input_miss : checked r#"var part={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){/v/[Symbol.replace]('',part);});"# = some true := by kernel_rfl

theorem input_default : checked r#"assert.sameValue(/u/[Symbol.replace]('pu'),'pundefined');"# = some true := by kernel_rfl

theorem input_borrowed : checked r#"assert.throws(TypeError,function(){RegExp.prototype[Symbol.replace].call(false, 'tmp');});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSubstitution.Controls

#print axioms JsProof.Test262.RegExpSubstitution.Controls.input_first
#print axioms JsProof.Test262.RegExpSubstitution.Controls.input_second
#print axioms JsProof.Test262.RegExpSubstitution.Controls.input_before
#print axioms JsProof.Test262.RegExpSubstitution.Controls.input_miss
#print axioms JsProof.Test262.RegExpSubstitution.Controls.input_default
#print axioms JsProof.Test262.RegExpSubstitution.Controls.input_borrowed
