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

theorem chars_escape : checked r#"var m=/\t\f/.exec("x\t\f");if((m===null)||(m[0]!=="\t\f")){throw new Test262Error('capture '+(m&&m[0]));}"# = some true := by kernel_rfl

theorem chars_vertical : checked r#"var m=/\v/.exec("x\u000b");if((m===null)||(m[0]!=="\u000b")){throw new Test262Error('capture '+(m&&m[0]));}"# = some true := by kernel_rfl

theorem chars_hex : checked r#"var m=/\x43/.exec("abC");if((m===null)||(m[0]!=="C")){throw new Test262Error('capture '+(m&&m[0]));}"# = some true := by kernel_rfl

theorem chars_unit : checked r#"var m=/\u03BB/.exec("aλz");if((m===null)||(m[0]!=="λ")){throw new Test262Error('capture '+(m&&m[0]));}"# = some true := by kernel_rfl

theorem chars_nul : checked r#"var m=(new RegExp("\\0")).exec("\u0000");if((m===null)||(m[0]!=="\u0000")){throw new Test262Error('capture '+(m&&m[0]));}"# = some true := by kernel_rfl

theorem chars_sequence : checked r#"var m=/\r/.exec("\r");if((m===null)||(m[0]!=="\r")){throw new Test262Error('capture '+(m&&m[0]));}var m=/\n/.exec("\n");if((m===null)||(m[0]!=="\n")){throw new Test262Error('capture '+(m&&m[0]));}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGuard.Controls

#print axioms JsProof.Test262.RegExpGuard.Controls.chars_escape
#print axioms JsProof.Test262.RegExpGuard.Controls.chars_vertical
#print axioms JsProof.Test262.RegExpGuard.Controls.chars_hex
#print axioms JsProof.Test262.RegExpGuard.Controls.chars_unit
#print axioms JsProof.Test262.RegExpGuard.Controls.chars_nul
#print axioms JsProof.Test262.RegExpGuard.Controls.chars_sequence
