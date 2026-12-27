import Test262StringGate
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGate.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_single : accepted " try{new String();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

theorem excluded_ordinary : accepted " try{String('ordinary');throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

theorem excluded_multiple : accepted "var w=new String; try{new w(other());throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

theorem excluded_unknown : accepted "var w=new String; try{missing();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

theorem excluded_shadow : accepted "var String=new String; try{String();throw new Test262Error('missed');}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

theorem excluded_wrong : accepted " try{String('x')();throw new Test262Error('missed');}catch(err){if(!(err instanceof Error)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

theorem excluded_catch_var : accepted " try{String('x')();throw new Test262Error('missed');}catch(err){if(!(other instanceof TypeError)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

theorem excluded_diagnostic : accepted " try{String('x')();throw accidental();}catch(err){if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}}" = false := by kernel_rfl

end JsProof.Test262.StringGate.Boundary

#print axioms JsProof.Test262.StringGate.Boundary.excluded_single
#print axioms JsProof.Test262.StringGate.Boundary.excluded_ordinary
#print axioms JsProof.Test262.StringGate.Boundary.excluded_multiple
#print axioms JsProof.Test262.StringGate.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringGate.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringGate.Boundary.excluded_wrong
#print axioms JsProof.Test262.StringGate.Boundary.excluded_catch_var
#print axioms JsProof.Test262.StringGate.Boundary.excluded_diagnostic
