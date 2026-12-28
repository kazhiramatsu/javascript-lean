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

theorem wrong_absent : checked r#"var q=/h/g; assert.throws(TypeError,function(){q.compile(q,undefined);});"# = some false := by kernel_rfl

theorem wrong_kind : checked r#"var f=RegExp.prototype.compile; assert.throws(SyntaxError,function(){f.call(null);});"# = some false := by kernel_rfl

theorem wrong_type : checked r#"var f=RegExp.prototype.compile; assert.sameValue(typeof f,"object"); assert.throws(TypeError,function(){f.call(false);});"# = some false := by kernel_rfl

theorem wrong_position : checked r#"var p=/a/g; p.lastIndex=4; assert.throws(TypeError,function(){p.compile(p,"");}); assert.sameValue(p.lastIndex,0);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCompileGuard.Controls

#print axioms JsProof.Test262.RegExpCompileGuard.Controls.wrong_absent
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.wrong_kind
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.wrong_type
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.wrong_position
