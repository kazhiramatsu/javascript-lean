import Test262RegExpUnicodeFlag
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpUnicodeFlag.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem builtin_hidden : checked r#"var token;token=/\uDE01/;Object.defineProperty(token,'unicode',{value:true});assert.notSameValue(token[Symbol.match]('\uD83D\uDE01z'),null);token=/\uDE01/v;Object.defineProperty(token,'unicodeSets',{value:false});assert.sameValue(token[Symbol.match]('\uD83D\uDE01z'),null);"# = some true := by kernel_rfl

theorem builtin_off : checked r#"var token;token=/\uDE01/u;Object.defineProperty(token,'unicode',{value:false});assert.sameValue(token[Symbol.match]('\uD83D\uDE01z'),null);"# = some true := by kernel_rfl

theorem builtin_truth : checked r#"var token;token=/\uDE01/;Object.defineProperty(token,'unicode',{value:true});assert.notSameValue(token[Symbol.match]('\uD83D\uDE01z'),null);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeFlag.Controls

#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.builtin_hidden
#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.builtin_off
#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.builtin_truth
