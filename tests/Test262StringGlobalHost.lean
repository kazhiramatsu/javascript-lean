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

theorem host_ordinary : checked r#"var toString = function () {return 'green';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='green'){throw new Test262Error('text '+result);}"# = some true := by kernel_rfl

theorem host_empty : checked r#"var toString = function () {return '';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!==''){throw new Test262Error('text '+result);}"# = some true := by kernel_rfl

theorem host_utf16 : checked r#"var toString = function () {return '\uD834\uDD1E';};var result=String(this); if(typeof result!=='string'){throw new Test262Error('kind '+typeof result);} if(result!=='\uD834\uDD1E'){throw new Test262Error('text '+result);}"# = some true := by kernel_rfl

end JsProof.Test262.StringGlobal.Controls

#print axioms JsProof.Test262.StringGlobal.Controls.host_ordinary
#print axioms JsProof.Test262.StringGlobal.Controls.host_empty
#print axioms JsProof.Test262.StringGlobal.Controls.host_utf16
