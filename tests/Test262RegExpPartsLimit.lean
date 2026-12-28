import Test262RegExpParts
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpParts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem limit_group : checked r#"var pieces=/(.)/[Symbol.split]('mn',2);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'m');"# = some true := by kernel_rfl

theorem limit_mod : checked r#"var pieces=/q/[Symbol.split]('mqp',-1);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');"# = some true := by kernel_rfl

theorem limit_turn : checked r#"var pieces=/q/[Symbol.split]('mqp',4294967297);assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'m');"# = some true := by kernel_rfl

theorem limit_repeat : checked r#"var pieces=/q/[Symbol.split]('mqp',1.8);assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'m');pieces=/x/[Symbol.split]('cxd',NaN);assert(Array.isArray(pieces));assert.sameValue(pieces.length,0);"# = some true := by kernel_rfl

theorem limit_zero : checked r#"var pieces=/z/[Symbol.split]('',0);assert(Array.isArray(pieces));assert.sameValue(pieces.length,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpParts.Controls

#print axioms JsProof.Test262.RegExpParts.Controls.limit_group
#print axioms JsProof.Test262.RegExpParts.Controls.limit_mod
#print axioms JsProof.Test262.RegExpParts.Controls.limit_turn
#print axioms JsProof.Test262.RegExpParts.Controls.limit_repeat
#print axioms JsProof.Test262.RegExpParts.Controls.limit_zero
