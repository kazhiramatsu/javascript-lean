import Test262RegExpCallback
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCallback.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem exit_method : checked r#"var cb=function(){return {toString:function(){throw new Test262Error();}};};assert.throws(Test262Error,function(){/n/[Symbol.replace]('mnp',cb);});"# = some true := by kernel_rfl

theorem exit_body : checked r#"var cb=function(){throw new Test262Error();};assert.throws(Test262Error,function(){/n/[Symbol.replace]('mnp',cb);});"# = some true := by kernel_rfl

theorem exit_miss : checked r#"var cb=function(){throw new Test262Error();};assert.sameValue(/x/[Symbol.replace]('mnp',cb),'mnp');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCallback.Controls

#print axioms JsProof.Test262.RegExpCallback.Controls.exit_method
#print axioms JsProof.Test262.RegExpCallback.Controls.exit_body
#print axioms JsProof.Test262.RegExpCallback.Controls.exit_miss
