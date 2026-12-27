import Test262StringWith
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringWith.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem with_text : checked r#"var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}"# = some true := by kernel_rfl

theorem with_pair : checked r#"var holder = new String('\uD83D\uDC23');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==2){throw new Test262Error('readback '+holder.length);}holder.length=true;if(holder.length!==2){throw new Test262Error('readback '+holder.length);}with(holder) length=false;if(holder.length!==2){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==2){throw new Test262Error('readback '+holder.length);}"# = some true := by kernel_rfl

theorem with_empty : checked r#"var holder = new String('');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==0){throw new Test262Error('readback '+holder.length);}holder.length='test';if(holder.length!==0){throw new Test262Error('readback '+holder.length);}with(holder) length=0n;if(holder.length!==0){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==0){throw new Test262Error('readback '+holder.length);}"# = some true := by kernel_rfl

end JsProof.Test262.StringWith.Controls

#print axioms JsProof.Test262.StringWith.Controls.with_text
#print axioms JsProof.Test262.StringWith.Controls.with_pair
#print axioms JsProof.Test262.StringWith.Controls.with_empty
