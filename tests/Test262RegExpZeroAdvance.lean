import Test262RegExpZero
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpZero.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem advance_late : checked r#"var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});"# = some true := by kernel_rfl

theorem advance_lock : checked r#"var update=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){Object.defineProperty(q,'lastIndex',{writable:false});return mine;}};};var q,pending;q=/x/g;q.exec=update;pending='';assert.throws(TypeError,function(){q[Symbol.match]('z');});"# = some true := by kernel_rfl

theorem advance_first : checked r#"var q=/x/g;q.exec=function(){return {0:{toString:function(){throw new Test262Error('result');}}};};assert.throws(Test262Error,function(){q[Symbol.match]('z');});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpZero.Controls

#print axioms JsProof.Test262.RegExpZero.Controls.advance_late
#print axioms JsProof.Test262.RegExpZero.Controls.advance_lock
#print axioms JsProof.Test262.RegExpZero.Controls.advance_first
