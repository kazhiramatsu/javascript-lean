import Test262RegExpZero
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpZero.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var q=/x/g;var pending;q.exec=function(){var q=pending;if(q===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return q;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_mixed : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return pending;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_equality : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine==null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_other : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){r.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_index : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 1(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_late : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return\nmine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_detach : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_args : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(v){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_wrong : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={toString:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});" = false := by kernel_rfl

theorem excluded_trailing : accepted "var q=/x/g;var pending;q.exec=function(){var mine=pending;if(mine===null){return null;}pending=null;return {get 0(){q.lastIndex={valueOf:function(){throw new Test262Error('cursor');}};return mine;}};};pending='';assert.throws(Test262Error,function(){q[Symbol.match]('z');});void 0;" = false := by kernel_rfl

end JsProof.Test262.RegExpZero.Boundary

#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_mixed
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_equality
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_late
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_detach
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_args
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpZero.Boundary.excluded_trailing
