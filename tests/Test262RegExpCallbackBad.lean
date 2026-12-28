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

theorem bad_box : checked r#"var cb=function(){return {toString:function(){return 'x';},valueOf:function(){throw new Test262Error('skip');},};};assert.sameValue(/n/[Symbol.replace]('mnp',cb),'m[object Object]p');"# = some false := by kernel_rfl

theorem bad_pos : checked r#"var rule=/m/;var hit={length:1,0:'',index:{valueOf:function(){return 1.7;}}};rule.exec=function(){return hit;};var cb=function(part,idx){return idx;};assert.sameValue(rule[Symbol.replace]('pqrs',cb),'pq2rs');"# = some false := by kernel_rfl

theorem bad_throw : checked r#"var cb=function(){return {toString:function(){throw new Test262Error();}};};assert.throws(TypeError,function(){/n/[Symbol.replace]('mnp',cb);});"# = some false := by kernel_rfl

theorem bad_position : checked r#"var cb=function(part,index){return index;};assert.sameValue(/(n)/[Symbol.replace]('mnp',cb),'m1p');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCallback.Controls

#print axioms JsProof.Test262.RegExpCallback.Controls.bad_box
#print axioms JsProof.Test262.RegExpCallback.Controls.bad_pos
#print axioms JsProof.Test262.RegExpCallback.Controls.bad_throw
#print axioms JsProof.Test262.RegExpCallback.Controls.bad_position
