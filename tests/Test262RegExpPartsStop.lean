import Test262RegExpParts
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpParts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem stop_primitive : checked r#"assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(null);});assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(Symbol.search);});"# = some true := by kernel_rfl

theorem stop_subject : checked r#"assert.throws(TypeError,function(){/e/[Symbol.split](Symbol.replace);});"# = some true := by kernel_rfl

theorem stop_limit : checked r#"var obj={valueOf:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){/./[Symbol.split]('abc',obj);});"# = some true := by kernel_rfl

theorem stop_order : checked r#"var obj={valueOf:function(){throw new Test262Error();}};assert.throws(TypeError,function(){/q/[Symbol.split](Symbol.split,obj);});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpParts.Controls

#print axioms JsProof.Test262.RegExpParts.Controls.stop_primitive
#print axioms JsProof.Test262.RegExpParts.Controls.stop_subject
#print axioms JsProof.Test262.RegExpParts.Controls.stop_limit
#print axioms JsProof.Test262.RegExpParts.Controls.stop_order
