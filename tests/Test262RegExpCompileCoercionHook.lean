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

theorem hook_pattern : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; r.lastIndex=3; assert.throws(Test262Error,function(){r.compile(e);}); assert.sameValue(r.lastIndex,3);"# = some true := by kernel_rfl

theorem hook_flags : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(Test262Error,function(){/q/.compile("?",e);}); assert.sameValue(r.source,new RegExp("ab","ig").source);"# = some true := by kernel_rfl

theorem hook_first : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,s);});"# = some true := by kernel_rfl

theorem hook_symbol : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(TypeError,function(){r.compile(s,e);});"# = some true := by kernel_rfl

theorem hook_flags_symbol : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(TypeError,function(){/xx/.compile("",s);});"# = some true := by kernel_rfl

theorem hook_repeat : checked r#"var s=Symbol(""); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e);}); assert.throws(Test262Error,function(){r.compile("z",e);}); assert.sameValue(r.test("aB"),true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileCoercion.Controls

#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.hook_pattern
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.hook_flags
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.hook_first
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.hook_symbol
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.hook_flags_symbol
#print axioms JsProof.Test262.RegExpCompileCoercion.Controls.hook_repeat
