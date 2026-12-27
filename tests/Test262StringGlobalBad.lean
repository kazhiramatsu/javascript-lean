import Test262StringGlobal
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringGlobal.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_default : checked r#"var toString = function () {return 'value';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='[object Object]'){throw new Test262Error('text '+result);}"# = some false := by kernel_rfl

theorem bad_type : checked r#"var toString = function () {return 'value';};var result=String(this); if(typeof result!=='object'){throw new Test262Error('kind '+typeof result);} if(result!=='value'){throw new Test262Error('text '+result);}"# = some false := by kernel_rfl

theorem bad_case : checked r#"var toString = function () {return 'a';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='A'){throw new Test262Error('text '+result);}"# = some false := by kernel_rfl

end JsProof.Test262.StringGlobal.Controls

#print axioms JsProof.Test262.StringGlobal.Controls.bad_default
#print axioms JsProof.Test262.StringGlobal.Controls.bad_type
#print axioms JsProof.Test262.StringGlobal.Controls.bad_case
