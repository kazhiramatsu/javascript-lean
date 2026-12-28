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

theorem custom_parent : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;data.groups={foo:"F"};Object.getPrototypeOf(data.groups).bar="B";return data;}};const rx=new Custom();const out=rx.exec("xv");assert(out.hasOwnProperty("groups"));assert.sameValue("Bv","xv".replace(rx,"$<bar>"));"# = some true := by kernel_rfl

theorem custom_first : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;data.groups={foo:"F"};Object.getPrototypeOf(data.groups).bar="B";return data;}};const rx=new Custom();const out=rx.exec("xv");assert.sameValue(Object.getPrototypeOf(out),Array.prototype);assert.sameValue("F",out.groups.foo);assert.sameValue("Fv","xv".replace(rx,"$<foo>"));"# = some true := by kernel_rfl

theorem custom_shared : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;return data;}};const rx=new Custom();const out=rx.exec("xv");assert.sameValue(false,out.hasOwnProperty("groups"));Array.prototype.groups={foo:"Q"};Object.getPrototypeOf(Array.prototype.groups).bar="H";assert.sameValue("Qv","xv".replace(rx,"$<foo>"));assert.sameValue("Hv","xv".replace(rx,"$<bar>"));Array.prototype.groups=undefined;"# = some true := by kernel_rfl

theorem custom_reset : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;return data;}};const rx=new Custom();const out=rx.exec("xv");Array.prototype.groups={foo:"Q"};Object.getPrototypeOf(Array.prototype.groups).bar="H";Array.prototype.groups=undefined;assert.sameValue("$<foo>v","xv".replace(rx,"$<foo>"));"# = some true := by kernel_rfl

theorem custom_mask : checked r#"class Custom extends RegExp{exec(inp){const data=["x","R"];data.index=0;data.groups={foo:"F"};Object.getPrototypeOf(data.groups).bar="B";return data;}};const rx=new Custom();const out=rx.exec("xv");Array.prototype.groups={foo:"Q"};Object.getPrototypeOf(Array.prototype.groups).bar="H";assert.sameValue("Fv","xv".replace(rx,"$<foo>"));assert.sameValue("Bv","xv".replace(rx,"$<bar>"));Array.prototype.groups=undefined;"# = some true := by kernel_rfl

end JsProof.Test262.RegExpShadow.Controls

#print axioms JsProof.Test262.RegExpShadow.Controls.custom_parent
#print axioms JsProof.Test262.RegExpShadow.Controls.custom_first
#print axioms JsProof.Test262.RegExpShadow.Controls.custom_shared
#print axioms JsProof.Test262.RegExpShadow.Controls.custom_reset
#print axioms JsProof.Test262.RegExpShadow.Controls.custom_mask
