import Test262StringGate
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringGate.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem call_primitive : checked r#" try{String('s')();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

theorem call_box : checked r#"var s=new String('x'); try{s();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

theorem call_object : checked r#"var s=new Object('x'); try{s();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

theorem call_intrinsic : checked r#"var F=String; try{F();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some false := by kernel_rfl

theorem call_direct : checked r#" try{new String('hello')();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

end JsProof.Test262.StringGate.Controls

#print axioms JsProof.Test262.StringGate.Controls.call_primitive
#print axioms JsProof.Test262.StringGate.Controls.call_box
#print axioms JsProof.Test262.StringGate.Controls.call_object
#print axioms JsProof.Test262.StringGate.Controls.call_intrinsic
#print axioms JsProof.Test262.StringGate.Controls.call_direct
