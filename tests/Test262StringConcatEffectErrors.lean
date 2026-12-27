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

theorem errors_result : checked r#"var box=new String('before');
box.concat('after');
if(box!='beforeafter'){throw new Test262Error('box '+box);}"# = some false := by kernel_rfl

theorem errors_unchanged : checked r#"var box=new String('abc');
box.concat(1);
if(box!='abc1'){throw new Test262Error('box '+box);}"# = some false := by kernel_rfl

theorem errors_receiver : checked r#"var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};
base.concat=String.prototype.concat;
try{String.prototype.concat.call(base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='bad'){throw new Test262Error('different '+err);}}
var late;"# = some false := by kernel_rfl

theorem errors_normal : checked r#"var base={toString(){return 'x';}};var bad={toString(){throw 'bad';}};
base.concat=String.prototype.concat;
try{String.prototype.concat.call(base,late);throw new Test262Error('missing');}catch(err){if(err!=='bad'){throw new Test262Error('different '+err);}}
var late;"# = some false := by kernel_rfl

end JsProof.Test262.StringConcatEffect.Controls

#print axioms JsProof.Test262.StringConcatEffect.Controls.errors_result
#print axioms JsProof.Test262.StringConcatEffect.Controls.errors_unchanged
#print axioms JsProof.Test262.StringConcatEffect.Controls.errors_receiver
#print axioms JsProof.Test262.StringConcatEffect.Controls.errors_normal
