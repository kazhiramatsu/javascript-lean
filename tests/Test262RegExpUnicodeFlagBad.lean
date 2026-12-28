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

theorem bad_match : checked r#"var token;token=/\uDE01/u;Object.defineProperty(token,'unicode',{value:false});assert.notSameValue(token[Symbol.match]('\uD83D\uDE01z'),null);"# = some false := by kernel_rfl

theorem bad_flag : checked r#"var token;token=/\uDE01/;Object.defineProperty(token,'unicode',{value:true});assert.sameValue(token[Symbol.match]('\uD83D\uDE01z'),null);"# = some false := by kernel_rfl

theorem bad_step : checked r#"var target=/^|\uDE01/g;Object.defineProperty(target,'unicode',{writable:true});target.unicode=Symbol.match;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D*z');"# = some false := by kernel_rfl

theorem bad_history : checked r#"var target=/^|\uDE01/g;Object.defineProperty(target,'unicode',{writable:true});target.unicode=false;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D*z');target.unicode=true;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D*z');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeFlag.Controls

#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.bad_match
#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.bad_flag
#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.bad_step
#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.bad_history
