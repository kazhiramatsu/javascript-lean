import Test262RegExpCompileGuard
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileGuard.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem guard_falsy : checked r#"var rx=/q/g; rx.lastIndex=6; assert.sameValue(typeof RegExp.prototype.compile,"function"); assert.throws(TypeError,function(){rx.compile(rx,false);}); assert.throws(TypeError,function(){rx.compile(rx,0);}); assert.sameValue(rx.lastIndex,6);"# = some true := by kernel_rfl

theorem guard_objects : checked r#"var p=/a/; assert.throws(TypeError,function(){p.compile(p,{});}); assert.throws(TypeError,function(){p.compile(p,[]);});"# = some true := by kernel_rfl

theorem guard_null : checked r#"var q=/h/i; assert.throws(TypeError,function(){q.compile(q,null);}); assert.throws(TypeError,function(){q.compile(q,"");});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileGuard.Controls

#print axioms JsProof.Test262.RegExpCompileGuard.Controls.guard_falsy
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.guard_objects
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.guard_null
