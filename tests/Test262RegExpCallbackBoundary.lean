import Test262RegExpCallback
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCallback.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_receiver : accepted "var cb=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.search]('mnp',cb),'mxp');" = false := by kernel_rfl

theorem excluded_missing : accepted "var cb=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.replace]('mnp',other),'mxp');" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var cb=function(){return {toString:function(){return 'x';},toString:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mxp');" = false := by kernel_rfl

theorem excluded_reassign : accepted "var cb=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};cb=null;assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mxp');" = false := by kernel_rfl

theorem excluded_param : accepted "var cb=function(idx,idx,source){return source;};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mmnpp');" = false := by kernel_rfl

theorem excluded_formal : accepted "var cb=function(part,idx,source){return captured;};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mmnpp');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var rule=/m/;var hit={length:1,0:'',index:{valueOf:function(){return 1.7;}}};rule.exec=function(){return hit;};var hit=function(part,idx){return idx;};assert.sameValue(rule[Symbol.replace]('pqrs',hit),'p1qrs');" = false := by kernel_rfl

theorem excluded_harness : accepted "var Test262Error=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.replace]('mnp',Test262Error),'mxp');" = false := by kernel_rfl

theorem excluded_member : accepted "var cb=function(){return {toString:function(){return 'x';},other:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mxp');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var cb=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mxp');cb();" = false := by kernel_rfl

end JsProof.Test262.RegExpCallback.Boundary

#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_reassign
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_param
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_formal
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_harness
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_member
#print axioms JsProof.Test262.RegExpCallback.Boundary.excluded_trailing
