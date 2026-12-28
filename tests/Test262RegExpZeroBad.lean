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

theorem bad_type : checked r#"var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(TypeError,function(){q[Symbol.match]('z');});"# = some false := by kernel_rfl

theorem bad_lock : checked r#"var update=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){Object.defineProperty(q,'lastIndex',{writable:false});return mine;}};};var q,pending;q=/x/g;q.exec=update;pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});"# = some false := by kernel_rfl

theorem bad_nonempty : checked r#"var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='a';assert.throws(Test262Error,function(){q[Symbol.match]('z');});"# = some false := by kernel_rfl

theorem bad_skipped : checked r#"var update=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){Object.defineProperty(q,'lastIndex',{writable:false});return mine;}};};var q,pending;q=/x/g;q.exec=update;pending='a';assert.throws(TypeError,function(){q[Symbol.match]('z');});"# = some false := by kernel_rfl

theorem bad_initial : checked r#"var q=/x/g;q.exec=function(){return {0:{toString:function(){throw new Test262Error('result');}}};};assert.throws(TypeError,function(){q[Symbol.match]('z');});"# = some false := by kernel_rfl

theorem bad_single : checked r#"var q=/x/;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpZero.Controls

#print axioms JsProof.Test262.RegExpZero.Controls.bad_type
#print axioms JsProof.Test262.RegExpZero.Controls.bad_lock
#print axioms JsProof.Test262.RegExpZero.Controls.bad_nonempty
#print axioms JsProof.Test262.RegExpZero.Controls.bad_skipped
#print axioms JsProof.Test262.RegExpZero.Controls.bad_initial
#print axioms JsProof.Test262.RegExpZero.Controls.bad_single
