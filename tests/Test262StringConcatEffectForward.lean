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

theorem forward_receiver : checked r#"var base={toString(){throw 'base';}};var bad={toString(){throw 'bad';}};
base.concat=String.prototype.concat;
try{String.prototype.concat.call(base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='base'){throw new Test262Error('different '+err);}}
var late;"# = some true := by kernel_rfl

theorem forward_first : checked r#"var base={toString(){return 'x';}};var bad={toString(){throw 'bad';}};
base.concat=String.prototype.concat;
try{String.prototype.concat.call(base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='bad'){throw new Test262Error('different '+err);}}
var late;"# = some true := by kernel_rfl

theorem forward_later : checked r#"var base={toString(){return 'x';}};var bad={toString(){throw 'bad';}};
try{String.prototype.concat.call(base,0,base,bad,late);throw new Test262Error('missing');}catch(err){if(err!=='bad'){throw new Test262Error('different '+err);}}
var late;"# = some true := by kernel_rfl

theorem forward_primitive : checked r#"var base={toString(){return 'x';}};var bad={toString(){throw 'bad';}};
try{String.prototype.concat.call(2,'prior',bad);throw new Test262Error('missing');}catch(err){if(err!=='bad'){throw new Test262Error('different '+err);}}
var late;"# = some true := by kernel_rfl

end JsProof.Test262.StringConcatEffect.Controls

#print axioms JsProof.Test262.StringConcatEffect.Controls.forward_receiver
#print axioms JsProof.Test262.StringConcatEffect.Controls.forward_first
#print axioms JsProof.Test262.StringConcatEffect.Controls.forward_later
#print axioms JsProof.Test262.StringConcatEffect.Controls.forward_primitive
