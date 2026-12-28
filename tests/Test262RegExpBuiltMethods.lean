import Test262RegExpBuilt
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpBuilt.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem methods_return : checked r#"var z=new RegExp(function(){return 'a|[]';}(),'ys');assert.sameValue(z.sticky,true);assert.notSameValue(typeof z.source,'undefined');"# = some true := by kernel_rfl

theorem methods_pattern : checked r#"var z=new RegExp({toString:function(){return 'x';}},(function(){return 'y';})());assert.sameValue(z.sticky,true);"# = some true := by kernel_rfl

theorem methods_pair : checked r#"var z=new RegExp({toString:void 0,valueOf(){return '[d-z]';}},{toString:void 0,valueOf(){return 'ms';}});assert.sameValue(z.multiline,true);assert.sameValue(z.dotAll,true);assert.sameValue(z.lastIndex,0);"# = some true := by kernel_rfl

theorem methods_boxed : checked r#"var z=new RegExp(new Object('p{2}'),new Object('ig'));assert.sameValue(z.global,true);assert.sameValue(z.ignoreCase,true);"# = some true := by kernel_rfl

theorem methods_skip : checked r#"var z=new RegExp('x',{toString(){return 's';},valueOf(){throw 'late';}});assert.sameValue(z.dotAll,true);"# = some true := by kernel_rfl

theorem methods_symbol : checked r#"var z=new RegExp('x',{[Symbol.toPrimitive](){return 'm';},toString(){throw 'late';}});assert.sameValue(z.multiline,true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBuilt.Controls

#print axioms JsProof.Test262.RegExpBuilt.Controls.methods_return
#print axioms JsProof.Test262.RegExpBuilt.Controls.methods_pattern
#print axioms JsProof.Test262.RegExpBuilt.Controls.methods_pair
#print axioms JsProof.Test262.RegExpBuilt.Controls.methods_boxed
#print axioms JsProof.Test262.RegExpBuilt.Controls.methods_skip
#print axioms JsProof.Test262.RegExpBuilt.Controls.methods_symbol
