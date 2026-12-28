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

theorem call_object : checked r#"var cb=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mxp');"# = some true := by kernel_rfl

theorem call_twice : checked r#"var cb=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/g[Symbol.replace]('mnnp',cb),'mxxp');"# = some true := by kernel_rfl

theorem call_offset : checked r#"var rule=/m/;var hit={length:1,0:'',index:{valueOf:function(){return 1.7;}}};rule.exec=function(){return hit;};var cb=function(part,idx){return idx;};assert.sameValue(rule[Symbol.replace]('pqrs',cb),'p1qrs');"# = some true := by kernel_rfl

theorem call_subject : checked r#"var cb=function(part,idx,source){return source;};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mmnpp');"# = some true := by kernel_rfl

theorem call_capture : checked r#"var cb=function(match,index){return index;};assert.sameValue(/(n)/[Symbol.replace]('mnp',cb),'mnp');"# = some true := by kernel_rfl

theorem call_absent : checked r#"var cb=function(match,index,source,after){return after;};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'mundefinedp');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCallback.Controls

#print axioms JsProof.Test262.RegExpCallback.Controls.call_object
#print axioms JsProof.Test262.RegExpCallback.Controls.call_twice
#print axioms JsProof.Test262.RegExpCallback.Controls.call_offset
#print axioms JsProof.Test262.RegExpCallback.Controls.call_subject
#print axioms JsProof.Test262.RegExpCallback.Controls.call_capture
#print axioms JsProof.Test262.RegExpCallback.Controls.call_absent
