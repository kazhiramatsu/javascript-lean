import Test262RegExpMatchError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem lookup_ctor : checked r#"var item=/./;Object.defineProperty(item,'constructor',{get(){throw new Test262Error('sentinel');}});assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});"# = some true := by kernel_rfl

theorem lookup_flags : checked r#"var item=/./;Object.defineProperty(item,'flags',{get(){throw new Test262Error('sentinel');}});assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});"# = some true := by kernel_rfl

theorem lookup_species : checked r#"var item=/./;item.constructor={get [Symbol.species](){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});"# = some true := by kernel_rfl

theorem lookup_match : checked r#"var item={get [Symbol.match](){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.matchAll].call(item,'s');});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpMatchError.Controls

#print axioms JsProof.Test262.RegExpMatchError.Controls.lookup_ctor
#print axioms JsProof.Test262.RegExpMatchError.Controls.lookup_flags
#print axioms JsProof.Test262.RegExpMatchError.Controls.lookup_species
#print axioms JsProof.Test262.RegExpMatchError.Controls.lookup_match
