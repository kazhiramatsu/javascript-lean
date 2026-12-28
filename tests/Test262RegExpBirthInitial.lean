import Test262RegExpBirth
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpBirth.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem initial_empty : checked r#"var bound = new RegExp("");
"# = some true := by kernel_rfl

theorem initial_single : checked r#"var bound = /a/gi;
if (bound.global !== true) { throw new Test262Error("observed " + (bound.global)); }"# = some true := by kernel_rfl

theorem initial_modes : checked r#"var bound = /(?:)/mgi;
if (bound.global !== true) { throw new Test262Error("observed " + (bound.global)); }
if (bound.multiline !== true) { throw new Test262Error("observed " + (bound.multiline)); }
if (bound.ignoreCase !== true) { throw new Test262Error("observed " + (bound.ignoreCase)); }"# = some true := by kernel_rfl

theorem initial_repeated : checked r#"var bound = /x/y;
if (bound.sticky !== true) { throw new Test262Error("observed " + (bound.sticky)); }
if (bound.sticky !== true) { throw new Test262Error("observed " + (bound.sticky)); }
if (bound.global !== false) { throw new Test262Error("observed " + (bound.global)); }"# = some true := by kernel_rfl

theorem initial_scope : checked r#"var bound = /(?i:q)/;
if (bound.ignoreCase !== false) { throw new Test262Error("observed " + (bound.ignoreCase)); }"# = some true := by kernel_rfl

theorem initial_constructor : checked r#"var bound = new RegExp("ab", "sig");
if (bound.dotAll !== true) { throw new Test262Error("observed " + (bound.dotAll)); }
if (bound.unicodeSets !== false) { throw new Test262Error("observed " + (bound.unicodeSets)); }"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBirth.Controls

#print axioms JsProof.Test262.RegExpBirth.Controls.initial_empty
#print axioms JsProof.Test262.RegExpBirth.Controls.initial_single
#print axioms JsProof.Test262.RegExpBirth.Controls.initial_modes
#print axioms JsProof.Test262.RegExpBirth.Controls.initial_repeated
#print axioms JsProof.Test262.RegExpBirth.Controls.initial_scope
#print axioms JsProof.Test262.RegExpBirth.Controls.initial_constructor
