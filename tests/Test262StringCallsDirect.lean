import Test262StringCalls
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCalls.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_index : checked r#"if ("abba".indexOf("b") !== 1) {throw new Test262Error("position " + ("abba".indexOf("b")));}"# = some true := by kernel_rfl

theorem direct_false : checked r#"if ("abba".indexOf("b") !== 2) {throw new Test262Error("position " + ("abba".indexOf("b")));}"# = some false := by kernel_rfl

theorem direct_type : checked r#"var src=new String("hello"); if(typeof src.slice() !== "string"){throw new Test262Error("type " + typeof src.slice());}"# = some true := by kernel_rfl

theorem direct_zero : checked r#"if ("abc".indexOf("a") !== -0) { throw new Test262Error("strict equality"); }"# = some true := by kernel_rfl

theorem direct_same_zero : checked r#"assert.sameValue("abc".indexOf("a"),-0);"# = some false := by kernel_rfl

theorem direct_nan : checked r#"assert.sameValue("".charCodeAt(1),NaN);"# = some true := by kernel_rfl

theorem direct_strict_nan : checked r#"if ("".charCodeAt(1) !== NaN) { throw new Test262Error("not equal"); }"# = some false := by kernel_rfl

theorem direct_hoist : checked r#"if (new String(31).charAt(i) !== "3") { throw new Test262Error("index"); } var i;"# = some true := by kernel_rfl

theorem direct_iife : checked r#"if (function(){return "abc";}().slice(function(){return 1;}()) !== "bc") {throw new Test262Error("closure");}"# = some true := by kernel_rfl

theorem direct_discard : checked r#"if (String(17).charCodeAt(void 0) !== 49) {throw new Test262Error("numeric");}"# = some true := by kernel_rfl

theorem direct_diagnostic : checked r#"if ("hello".substring(4,1) !== "ell") {throw new Test262Error("different " + "x".charAt(Symbol()));}"# = some true := by kernel_rfl

theorem direct_nested : checked r#"var s=new String("hello"); if(s.slice(0,s.length+1).slice(-2)!=="lo"){throw new Test262Error("bounds");}"# = some true := by kernel_rfl

theorem direct_escape : checked r#"if ("\uD835\uDFCE".charCodeAt(1) !== 0xDFCE) {throw new Test262Error("unit");}"# = some true := by kernel_rfl

end JsProof.Test262.StringCalls.Controls

#print axioms JsProof.Test262.StringCalls.Controls.direct_index
#print axioms JsProof.Test262.StringCalls.Controls.direct_false
#print axioms JsProof.Test262.StringCalls.Controls.direct_type
#print axioms JsProof.Test262.StringCalls.Controls.direct_zero
#print axioms JsProof.Test262.StringCalls.Controls.direct_same_zero
#print axioms JsProof.Test262.StringCalls.Controls.direct_nan
#print axioms JsProof.Test262.StringCalls.Controls.direct_strict_nan
#print axioms JsProof.Test262.StringCalls.Controls.direct_hoist
#print axioms JsProof.Test262.StringCalls.Controls.direct_iife
#print axioms JsProof.Test262.StringCalls.Controls.direct_discard
#print axioms JsProof.Test262.StringCalls.Controls.direct_diagnostic
#print axioms JsProof.Test262.StringCalls.Controls.direct_nested
#print axioms JsProof.Test262.StringCalls.Controls.direct_escape
