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

theorem keep_flags : checked r#"var r=/c/ig; r.lastIndex=7; assert.throws(SyntaxError,function(){r.compile("d","yy");}); assert.sameValue(r.lastIndex,7); assert.sameValue(r.toString(),new RegExp("c","ig").toString());"# = some true := by kernel_rfl

theorem keep_escape : checked r#"var r=/test/ig; assert.throws(SyntaxError,function(){r.compile("\\4","u");}); assert.sameValue(r.test("TesT"),true);"# = some true := by kernel_rfl

theorem keep_limit : checked r#"var r=/q/; assert.throws(SyntaxError,function(){r.compile(".{8,6}");}); assert.sameValue(r.source,new RegExp("q").source);"# = some true := by kernel_rfl

theorem keep_brand : checked r#"var r=/t/g; r.lastIndex=8; assert.throws(TypeError,function(){r.compile(r,"");}); assert.sameValue(r.lastIndex,8);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpRecompile.Controls

#print axioms JsProof.Test262.RegExpRecompile.Controls.keep_flags
#print axioms JsProof.Test262.RegExpRecompile.Controls.keep_escape
#print axioms JsProof.Test262.RegExpRecompile.Controls.keep_limit
#print axioms JsProof.Test262.RegExpRecompile.Controls.keep_brand
