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

theorem construct_intrinsic : checked r#"var F=String; try{new F();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some false := by kernel_rfl

theorem construct_box : checked r#"var w=new Object('bar'); try{new w;throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

theorem construct_primitive : checked r#"var w=String('x'); try{new w();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

theorem construct_double : checked r#" try{new new String('hello');throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

theorem construct_object : checked r#" try{new new Object('hello')();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}"# = some true := by kernel_rfl

end JsProof.Test262.StringGate.Controls

#print axioms JsProof.Test262.StringGate.Controls.construct_intrinsic
#print axioms JsProof.Test262.StringGate.Controls.construct_box
#print axioms JsProof.Test262.StringGate.Controls.construct_primitive
#print axioms JsProof.Test262.StringGate.Controls.construct_double
#print axioms JsProof.Test262.StringGate.Controls.construct_object
