import Test262StringWith
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringWith.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_different : accepted "var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(String) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}" = false := by kernel_rfl

theorem excluded_mutation : accepted "var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) other=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}" = false := by kernel_rfl

theorem excluded_newline : accepted "var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length\n++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}" = false := by kernel_rfl

theorem excluded_sequence : accepted "var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=1;" = false := by kernel_rfl

theorem excluded_masked : accepted "var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder[Symbol.unscopables]={length:true}; with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}" = false := by kernel_rfl

theorem excluded_strict : accepted "\"use strict\";var holder = new String('x');if (!(holder.hasOwnProperty('length'))){throw new Test262Error('missing '+holder.hasOwnProperty('length'));}if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length=-99;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}with(holder) length=1;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}holder.length++;if(holder.length!==1){throw new Test262Error('readback '+holder.length);}" = false := by kernel_rfl

end JsProof.Test262.StringWith.Boundary

#print axioms JsProof.Test262.StringWith.Boundary.excluded_different
#print axioms JsProof.Test262.StringWith.Boundary.excluded_mutation
#print axioms JsProof.Test262.StringWith.Boundary.excluded_newline
#print axioms JsProof.Test262.StringWith.Boundary.excluded_sequence
#print axioms JsProof.Test262.StringWith.Boundary.excluded_masked
#print axioms JsProof.Test262.StringWith.Boundary.excluded_strict
