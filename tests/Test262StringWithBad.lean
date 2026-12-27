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

theorem bad_initial : checked r#"var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==2){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}"# = some false := by kernel_rfl

theorem bad_direct : checked r#"var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==2){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}"# = some false := by kernel_rfl

theorem bad_scope : checked r#"var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==2){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}"# = some false := by kernel_rfl

theorem bad_post : checked r#"var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==2){throw new Test262Error('readback '+holder.length);}"# = some false := by kernel_rfl

end JsProof.Test262.StringWith.Controls

#print axioms JsProof.Test262.StringWith.Controls.bad_initial
#print axioms JsProof.Test262.StringWith.Controls.bad_direct
#print axioms JsProof.Test262.StringWith.Controls.bad_scope
#print axioms JsProof.Test262.StringWith.Controls.bad_post
