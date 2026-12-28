import Test262RegExpQuery
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpQuery.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_conversion : checked r#"var obj={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){/q/[Symbol.search](obj);});assert.throws(TypeError,function(){/q/[Symbol.search](Symbol.search);});"# = some true := by kernel_rfl

theorem errors_omitted : checked r#"assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call();});"# = some true := by kernel_rfl

theorem errors_symbol : checked r#"assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(Symbol.search);});"# = some true := by kernel_rfl

theorem errors_realm : checked r#"assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(false);});assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(undefined);});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpQuery.Controls

#print axioms JsProof.Test262.RegExpQuery.Controls.errors_conversion
#print axioms JsProof.Test262.RegExpQuery.Controls.errors_omitted
#print axioms JsProof.Test262.RegExpQuery.Controls.errors_symbol
#print axioms JsProof.Test262.RegExpQuery.Controls.errors_realm
