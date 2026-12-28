import Test262RegExpRecompile
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpRecompile.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_rollback : checked r#"var re=/a/; Object.defineProperty(re,"lastIndex",{value:6,writable:false}); assert.throws(TypeError,function(){re.compile(/b/m);}); assert.sameValue(re.source,new RegExp("a").source);"# = some false := by kernel_rfl

theorem wrong_reset : checked r#"var re=/p/g; re.lastIndex=5; assert.throws(SyntaxError,function(){re.compile("?");}); assert.sameValue(re.lastIndex,0);"# = some false := by kernel_rfl

theorem wrong_exception : checked r#"var q=/left/; assert.throws(TypeError,function(){q.compile("{","u");});"# = some false := by kernel_rfl

theorem wrong_stale : checked r#"var r=/a/i; r.compile("z"); assert.sameValue(r.test("Z"),true);"# = some false := by kernel_rfl

theorem wrong_unchanged : checked r#"var r=/a/g; r.lastIndex=2; r.compile(/d/g); assert.sameValue(r.lastIndex,2);"# = some false := by kernel_rfl

theorem wrong_normal : checked r#"var r=/e/; assert.throws(SyntaxError,function(){r.compile("f");});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpRecompile.Controls

#print axioms JsProof.Test262.RegExpRecompile.Controls.wrong_rollback
#print axioms JsProof.Test262.RegExpRecompile.Controls.wrong_reset
#print axioms JsProof.Test262.RegExpRecompile.Controls.wrong_exception
#print axioms JsProof.Test262.RegExpRecompile.Controls.wrong_stale
#print axioms JsProof.Test262.RegExpRecompile.Controls.wrong_unchanged
#print axioms JsProof.Test262.RegExpRecompile.Controls.wrong_normal
