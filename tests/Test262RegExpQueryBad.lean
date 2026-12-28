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

theorem bad_match : checked r#"assert.sameValue(/b/g[Symbol.search]('abb'),2);"# = some false := by kernel_rfl

theorem bad_sticky : checked r#"assert.sameValue(/a/y[Symbol.search]('ba'),1);"# = some false := by kernel_rfl

theorem bad_coerce : checked r#"var obj={toString:function(){return 'through';}};assert.sameValue(/ou/[Symbol.search](obj),0);"# = some false := by kernel_rfl

theorem bad_kind : checked r#"var obj={toString:function(){throw new Test262Error();}};assert.throws(TypeError,function(){/q/[Symbol.search](obj);});assert.throws(TypeError,function(){/q/[Symbol.search](Symbol.search);});"# = some false := by kernel_rfl

theorem bad_omitted : checked r#"assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call();});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpQuery.Controls

#print axioms JsProof.Test262.RegExpQuery.Controls.bad_match
#print axioms JsProof.Test262.RegExpQuery.Controls.bad_sticky
#print axioms JsProof.Test262.RegExpQuery.Controls.bad_coerce
#print axioms JsProof.Test262.RegExpQuery.Controls.bad_kind
#print axioms JsProof.Test262.RegExpQuery.Controls.bad_omitted
