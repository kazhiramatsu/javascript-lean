import Test262RegExpShadow
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpShadow.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem builtin_shadow : checked r#"const rx=/(?<head>z)|(?<tail>y)/;const out=rx.exec("y");assert(out.hasOwnProperty("groups"));Array.prototype.groups={head:"Z",tail:"Y",other:"q"};assert.sameValue("","y".replace(rx,"$<head>"));assert.sameValue("y","y".replace(rx,"$<tail>"));Array.prototype.groups=undefined;"# = some true := by kernel_rfl

theorem builtin_missing : checked r#"const rx=/(?<head>z)|(?<tail>y)/;const out=rx.exec("y");Array.prototype.groups={head:"Z",tail:"Y",other:"q"};assert.sameValue("","y".replace(rx,"$<other>"));Array.prototype.groups=undefined;"# = some true := by kernel_rfl

theorem builtin_entries : checked r#"const rx=/(?<head>z)|(?<tail>y)/;const out=rx.exec("y");assert.sameValue(undefined,out.groups.head);assert.sameValue("y",out[2]);assert.sameValue(0,out.index);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpShadow.Controls

#print axioms JsProof.Test262.RegExpShadow.Controls.builtin_shadow
#print axioms JsProof.Test262.RegExpShadow.Controls.builtin_missing
#print axioms JsProof.Test262.RegExpShadow.Controls.builtin_entries
