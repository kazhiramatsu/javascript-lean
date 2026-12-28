import Test262RegExpArray
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpArray.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem number_pi : checked r#"var m=/\.1/.exec({toString:function(){return Math.PI;}});var want=['.1'];want.index=1;want.input='3.141592653589793';assert.sameValue(m.length,want.length);assert.sameValue(m.index,want.index);assert.sameValue(m.input,want.input);for(var k=0;k<want.length;k++){assert.sameValue(m[k],want[k]);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpArray.Controls

#print axioms JsProof.Test262.RegExpArray.Controls.number_pi
