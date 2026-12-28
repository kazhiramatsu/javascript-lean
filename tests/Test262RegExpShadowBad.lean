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

theorem bad_borrowed : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;return data;}};const rx=new Custom();const out=rx.exec("xv");Array.prototype.groups={foo:"Q"};Object.getPrototypeOf(Array.prototype.groups).bar="H";assert.sameValue("Fv","xv".replace(rx,"$<foo>"));Array.prototype.groups=undefined;"# = some false := by kernel_rfl

theorem bad_own : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;return data;}};const rx=new Custom();const out=rx.exec("xv");Array.prototype.groups={foo:"Q"};Object.getPrototypeOf(Array.prototype.groups).bar="H";assert(out.hasOwnProperty("groups"));Array.prototype.groups=undefined;"# = some false := by kernel_rfl

theorem bad_overwrite : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;data.groups={foo:"F"};Object.getPrototypeOf(data.groups).bar="B";return data;}};const rx=new Custom();const out=rx.exec("xv");Array.prototype.groups={foo:"Q"};Object.getPrototypeOf(Array.prototype.groups).bar="H";assert.sameValue("Qv","xv".replace(rx,"$<foo>"));Array.prototype.groups=undefined;"# = some false := by kernel_rfl

theorem bad_missing : checked r#"const rx=/(?<head>z)|(?<tail>y)/;const out=rx.exec("y");Array.prototype.groups={head:"Z",tail:"Y",other:"q"};assert.sameValue("q","y".replace(rx,"$<other>"));Array.prototype.groups=undefined;"# = some false := by kernel_rfl

theorem bad_slot : checked r#"const rx=/(?<head>z)|(?<tail>y)/;const out=rx.exec("y");assert.sameValue(undefined,out[2]);"# = some false := by kernel_rfl

theorem bad_exposed : checked r#"const rx=/(?<head>z)|(?<tail>y)/;const out=rx.exec("y");Array.prototype.groups={head:"Z",tail:"Y",other:"q"};assert.sameValue("Z","y".replace(rx,"$<head>"));Array.prototype.groups=undefined;"# = some false := by kernel_rfl

end JsProof.Test262.RegExpShadow.Controls

#print axioms JsProof.Test262.RegExpShadow.Controls.bad_borrowed
#print axioms JsProof.Test262.RegExpShadow.Controls.bad_own
#print axioms JsProof.Test262.RegExpShadow.Controls.bad_overwrite
#print axioms JsProof.Test262.RegExpShadow.Controls.bad_missing
#print axioms JsProof.Test262.RegExpShadow.Controls.bad_slot
#print axioms JsProof.Test262.RegExpShadow.Controls.bad_exposed
