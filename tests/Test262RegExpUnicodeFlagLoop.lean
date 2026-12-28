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

theorem loop_object : checked r#"var target=/^|\uDE01/g;Object.defineProperty(target,'unicode',{writable:true});target.unicode=false;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D*z');target.unicode={};assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D\uDE01z');"# = some true := by kernel_rfl

theorem loop_symbol : checked r#"var target=/^|\uDE01/g;Object.defineProperty(target,'unicode',{writable:true});target.unicode=Symbol.replace;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D\uDE01z');target.unicode=null;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D*z');target.unicode='yes';assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D\uDE01z');"# = some true := by kernel_rfl

theorem loop_zero : checked r#"var target=/^|\uDE01/g;Object.defineProperty(target,'unicodeSets',{writable:true});target.unicodeSets=NaN;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D*z');target.unicodeSets=-0;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D*z');target.unicodeSets=42;assert.sameValue(target[Symbol.replace]('\uD83D\uDE01z','*'),'*\uD83D\uDE01z');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeFlag.Controls

#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.loop_object
#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.loop_symbol
#print axioms JsProof.Test262.RegExpUnicodeFlag.Controls.loop_zero
