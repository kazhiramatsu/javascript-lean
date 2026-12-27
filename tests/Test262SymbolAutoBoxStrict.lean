import Test262SymbolAutoBox
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolAutoBox.Controls

private def checked (source : String) : Option (Bool × Bool) :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check false ss, check true ss)
    | none => none
  | .error _ => none

theorem strict_dot : checked r#"assert.throws(TypeError,function(){var x=Symbol();x.length=10;});"# = some (false,true) := by kernel_rfl

theorem strict_nested : checked r#"assert.throws(TypeError,function(){let x=Symbol('q');x[Symbol.iterator]=null;});assert.throws(TypeError,function(){var x=Symbol('q');x['y'+'z']=1;});"# = some (false,true) := by kernel_rfl

theorem strict_number : checked r#"assert.throws(TypeError,function(){const s=Symbol();s[62]=true;});"# = some (false,true) := by kernel_rfl

end JsProof.Test262.SymbolAutoBox.Controls

#print axioms JsProof.Test262.SymbolAutoBox.Controls.strict_dot
#print axioms JsProof.Test262.SymbolAutoBox.Controls.strict_nested
#print axioms JsProof.Test262.SymbolAutoBox.Controls.strict_number
