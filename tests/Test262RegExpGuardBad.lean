import Test262RegExpGuard
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpGuard.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_null : checked r#"var m=/z/.exec("tt");if((m===null)||(m[0]!=="tt")){throw new Test262Error('capture '+(m&&m[0]));}"# = some false := by kernel_rfl

theorem bad_first : checked r#"var m=/(x)/.exec("x");if((m===null)||(m[0]!=="X")){throw new Test262Error('capture '+(m&&m[0]));}"# = some false := by kernel_rfl

theorem bad_index : checked r#"var m=/(x)/.exec("x");if((m===null)||(m[2]!=="x")){throw new Test262Error('capture '+(m&&m[2]));}"# = some false := by kernel_rfl

theorem bad_range : checked r#"var m=/((k))/.exec("k");for(var j=1;j<=3;j++){if((m===null)||(m[j]!=="k")){throw new Test262Error('capture '+j+' was '+(m&&m[j]));}}"# = some false := by kernel_rfl

theorem bad_content : checked r#"var m=/(k)(z)/.exec("kz");for(var j=1;j<=2;j++){if((m===null)||(m[j]!=="k")){throw new Test262Error('capture '+j+' was '+(m&&m[j]));}}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpGuard.Controls

#print axioms JsProof.Test262.RegExpGuard.Controls.bad_null
#print axioms JsProof.Test262.RegExpGuard.Controls.bad_first
#print axioms JsProof.Test262.RegExpGuard.Controls.bad_index
#print axioms JsProof.Test262.RegExpGuard.Controls.bad_range
#print axioms JsProof.Test262.RegExpGuard.Controls.bad_content
