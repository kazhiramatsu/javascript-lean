import Test262StringConcatEffect
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringConcatEffect.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem retain_plain : checked r#"var box=new String('before');
box.concat('after');
if(box!='before'){throw new Test262Error('box '+box);}"# = some true := by kernel_rfl

theorem retain_empty : checked r#"var box=new String('');
box.concat();
if(box!=''){throw new Test262Error('box '+box);}"# = some true := by kernel_rfl

theorem retain_many : checked r#"var box=new String('x');
box.concat(1,true,undefined,42n);
if(box!='x'){throw new Test262Error('box '+box);}"# = some true := by kernel_rfl

theorem retain_surrogate : checked r#"var box=new String('\ud800');
box.concat('\udc00');
if(box!='\ud800'){throw new Test262Error('box '+box);}"# = some true := by kernel_rfl

end JsProof.Test262.StringConcatEffect.Controls

#print axioms JsProof.Test262.StringConcatEffect.Controls.retain_plain
#print axioms JsProof.Test262.StringConcatEffect.Controls.retain_empty
#print axioms JsProof.Test262.StringConcatEffect.Controls.retain_many
#print axioms JsProof.Test262.StringConcatEffect.Controls.retain_surrogate
