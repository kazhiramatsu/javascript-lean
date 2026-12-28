import Test262RegExpCustom
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCustom.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem custom_index : checked r#"var f={exec:function(){return {index:'answer'};}};assert.sameValue(RegExp.prototype[Symbol.search].call(f,'s'),'answer');"# = some true := by kernel_rfl

theorem custom_poison : checked r#"var p={get index(){throw new Test262Error();}};var f={exec(){return p;}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});"# = some true := by kernel_rfl

theorem custom_invalid : checked r#"var v;var f={exec:function(){return v;}};v=Symbol();assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});v=-3;assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});"# = some true := by kernel_rfl

theorem custom_throw : checked r#"var f={lastIndex:9,exec:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(f.lastIndex,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCustom.Controls

#print axioms JsProof.Test262.RegExpCustom.Controls.custom_index
#print axioms JsProof.Test262.RegExpCustom.Controls.custom_poison
#print axioms JsProof.Test262.RegExpCustom.Controls.custom_invalid
#print axioms JsProof.Test262.RegExpCustom.Controls.custom_throw
