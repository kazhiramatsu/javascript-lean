import Test262RegExpCompileCoercion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileCoercion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_order : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(TypeError,function(){r.compile(e,s);});"# = some false := by kernel_rfl

theorem wrong_syntax : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(SyntaxError,function(){r.compile("?",e);});"# = some false := by kernel_rfl

theorem wrong_brand : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(Test262Error,function(){/x/.compile(s);});"# = some false := by kernel_rfl

theorem wrong_index : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; r.lastIndex=1; assert.throws(Test262Error,function(){r.compile("",e);}); assert.sameValue(r.lastIndex,0);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCompileCoercion.Controls

#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.wrong_order
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.wrong_syntax
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.wrong_brand
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.wrong_index
