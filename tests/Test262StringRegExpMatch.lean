import Test262StringRegExp
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringRegExp.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem match_inherited : checked r#"const q=/./;assert.throws(TypeError,()=>{"abc".includes(q);});"# = some true := by kernel_rfl

theorem match_inherited_wrong : checked r#"const q=/./;assert.throws(Test262Error,()=>{"abc".includes(q);});"# = some false := by kernel_rfl

theorem match_undefined_branded : checked r#"const q=/./;Object.defineProperty(q,Symbol.match,{value:undefined});assert.throws(TypeError,()=>{"abc".endsWith(q);});"# = some true := by kernel_rfl

theorem match_undefined_plain : checked r#"const q={};Object.defineProperty(q,Symbol.match,{value:undefined});assert.throws(TypeError,()=>{"abc".endsWith(q);});"# = some false := by kernel_rfl

theorem match_plain : checked r#"const q={};assert.throws(TypeError,()=>{"abc".startsWith(q);});"# = some false := by kernel_rfl

theorem match_comment : checked r#"var item= /* /./ */ /./; assert.throws(TypeError,function(){"/./".startsWith(item);});"# = some true := by kernel_rfl

end JsProof.Test262.StringRegExp.Controls

#print axioms JsProof.Test262.StringRegExp.Controls.match_inherited
#print axioms JsProof.Test262.StringRegExp.Controls.match_inherited_wrong
#print axioms JsProof.Test262.StringRegExp.Controls.match_undefined_branded
#print axioms JsProof.Test262.StringRegExp.Controls.match_undefined_plain
#print axioms JsProof.Test262.StringRegExp.Controls.match_plain
#print axioms JsProof.Test262.StringRegExp.Controls.match_comment
