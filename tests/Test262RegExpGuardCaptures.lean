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

theorem captures_back : checked r#"var m=/(x)\1/.exec("axx");if((m===null)||(m[0]!=="xx")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!=="x")){throw new Test262Error('capture '+(m&&m[1]));}"# = some true := by kernel_rfl

theorem captures_forward : checked r#"var m=/\1(q)/.exec("qq");if((m===null)||(m[0]!=="q")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!=="q")){throw new Test262Error('capture '+(m&&m[1]));}"# = some true := by kernel_rfl

theorem captures_nested : checked r#"var m=/(((a)))\1\2\3/.exec("aaaa");if((m===null)||(m[0]!=="aaaa")){throw new Test262Error('capture '+(m&&m[0]));}for(var j=1;j<=3;j++){if((m===null)||(m[j]!=="a")){throw new Test262Error('capture '+j+' was '+(m&&m[j]));}}"# = some true := by kernel_rfl

theorem captures_case : checked r#"var m=/(c)\1/i.exec("cC");if((m===null)||(m[0]!=="cC")){throw new Test262Error('capture '+(m&&m[0]));}if((m===null)||(m[1]!=="c")){throw new Test262Error('capture '+(m&&m[1]));}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGuard.Controls

#print axioms JsProof.Test262.RegExpGuard.Controls.captures_back
#print axioms JsProof.Test262.RegExpGuard.Controls.captures_forward
#print axioms JsProof.Test262.RegExpGuard.Controls.captures_nested
#print axioms JsProof.Test262.RegExpGuard.Controls.captures_case
