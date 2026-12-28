import Test262RegExpDot
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpDot.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem flags_default : checked r#"for(let rx of [/^.$/,/^.$/m]){assert(rx.test("a"));assert(!rx.test("\n"), "control");}"# = some true := by kernel_rfl

theorem flags_dotall : checked r#"for(let rx of [/^.$/ms,/^.$/s]){assert(rx.test("\n"));assert(rx.test("\r"));assert(rx.test("\u2028"));assert(rx.test("\u2029"));}"# = some true := by kernel_rfl

theorem flags_mixed : checked r#"for(let rx of [/^.$/m,/^.$/smu]){assert(rx.test("π"));assert(rx.test("\u00A0"));assert(rx.test("\t"));}"# = some true := by kernel_rfl

theorem flags_unicode : checked r#"for(let rx of [/^.$/u,/^.$/um]){assert(!rx.test("\u2028"));assert(!rx.test("\n"));assert(!rx.test("\u2029"));assert(!rx.test("\r"));}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpDot.Controls

#print axioms JsProof.Test262.RegExpDot.Controls.flags_default
#print axioms JsProof.Test262.RegExpDot.Controls.flags_dotall
#print axioms JsProof.Test262.RegExpDot.Controls.flags_mixed
#print axioms JsProof.Test262.RegExpDot.Controls.flags_unicode
