import Test262RegExpMatchPoison
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchPoison.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_global : checked r#"var current=/./;current.constructor={[Symbol.species]:function(){return Object.defineProperty(/./,'global',{get(){throw new Test262Error();}});}};assert.throws(Test262Error,function(){current[Symbol.matchAll]('check');});"# = some false := by kernel_rfl

theorem bad_indices : checked r#"var current=/./g;current.constructor={[Symbol.species]:function(){return Object.defineProperty(/./,'hasIndices',{get(){throw new Test262Error();}});}};assert.throws(Test262Error,function(){current[Symbol.matchAll]('check');});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpMatchPoison.Controls

#print axioms JsProof.Test262.RegExpMatchPoison.Controls.bad_global
#print axioms JsProof.Test262.RegExpMatchPoison.Controls.bad_indices
