import Test262StringSurface
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSurface.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem keys_count : checked r#"var hits=0; for(var k in String){if(k==='prototype')hits++;} if(hits!==0){throw new Test262Error('unexpected '+hits);}"# = some true := by kernel_rfl

theorem keys_hidden : checked r#"if(!(String.hasOwnProperty('prototype'))){throw new Test262Error('descriptor '+String.hasOwnProperty('prototype'));} if(String.propertyIsEnumerable('prototype')){throw new Test262Error('visible');}"# = some true := by kernel_rfl

theorem keys_instance : checked r#"var s=new String('abc'); for(var k in s){if(k==='length'){throw new Test262Error('visible');}}"# = some true := by kernel_rfl

theorem keys_bad : checked r#"var hits=0; for(var k in String){if(k==='prototype')hits++;} if(hits!==1){throw new Test262Error('count '+hits);}"# = some false := by kernel_rfl

end JsProof.Test262.StringSurface.Controls

#print axioms JsProof.Test262.StringSurface.Controls.keys_count
#print axioms JsProof.Test262.StringSurface.Controls.keys_hidden
#print axioms JsProof.Test262.StringSurface.Controls.keys_instance
#print axioms JsProof.Test262.StringSurface.Controls.keys_bad
