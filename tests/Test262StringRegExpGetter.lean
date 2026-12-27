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

theorem getter_shadows : checked r#"const q=/./;Object.defineProperty(q,Symbol.match,{get:function(){throw new Test262Error("called");}});assert.throws(Test262Error,()=>{"abc".startsWith(q);});"# = some true := by kernel_rfl

theorem getter_overrides_brand : checked r#"const q=/./;Object.defineProperty(q,Symbol.match,{get:function(){throw new Test262Error("called");}});assert.throws(TypeError,()=>{"abc".includes(q);});"# = some false := by kernel_rfl

theorem getter_plain : checked r#"const q={};Object.defineProperty(q,Symbol.match,{get:function(){throw new Test262Error("called");}});assert.throws(Test262Error,()=>{"abc".includes(q);});"# = some true := by kernel_rfl

theorem getter_sequence : checked r#"const a={};Object.defineProperty(a,Symbol.match,{get:function(){throw new Test262Error("called");}});assert.throws(Test262Error,()=>{"abc".endsWith(a);});const b=/./;Object.defineProperty(b,Symbol.match,{get:function(){throw new Test262Error("called");}});assert.throws(Test262Error,()=>{"abc".startsWith(b);});const c=/./;assert.throws(TypeError,()=>{"abc".includes(c);});"# = some true := by kernel_rfl

theorem getter_wrong_prior : checked r#"const q={};Object.defineProperty(q,Symbol.match,{get:function(){throw new Test262Error("called");}});assert.throws(TypeError,()=>{"abc".includes(q);});"# = some false := by kernel_rfl

end JsProof.Test262.StringRegExp.Controls

#print axioms JsProof.Test262.StringRegExp.Controls.getter_shadows
#print axioms JsProof.Test262.StringRegExp.Controls.getter_overrides_brand
#print axioms JsProof.Test262.StringRegExp.Controls.getter_plain
#print axioms JsProof.Test262.StringRegExp.Controls.getter_sequence
#print axioms JsProof.Test262.StringRegExp.Controls.getter_wrong_prior
