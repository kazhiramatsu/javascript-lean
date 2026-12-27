import Test262StringPosition
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPosition.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_back : checked r#"assert.sameValue("abc".at(-2), "b"); assert.sameValue("abc".at(-4), undefined);"# = some true := by kernel_rfl

theorem direct_wrong_back : checked r#"assert.sameValue("abc".at(-2), "a");"# = some false := by kernel_rfl

theorem direct_units : checked r#"assert.sameValue("\uD834\uDD1E".at(0), "\uD834"); assert.sameValue("\uD834\uDD1E".codePointAt(0), 0x1D11E);"# = some true := by kernel_rfl

theorem direct_wrong_point : checked r#"assert.sameValue("\uD834\uDD1E".charCodeAt(0), 0x1D11E);"# = some false := by kernel_rfl

theorem direct_lone : checked r#"assert.sameValue("\uDD1E\uD834".codePointAt(0), 0xDD1E); assert.sameValue("\uD834".codePointAt(0), 0xD834);"# = some true := by kernel_rfl

theorem direct_missing : checked r#"assert.sameValue("".charAt(0), ""); assert.sameValue("".charCodeAt(0), NaN); assert.sameValue("".codePointAt(0), undefined);"# = some true := by kernel_rfl

theorem direct_parsing : checked r#"assert.sameValue("xyz".charAt(" +00200.0000E-0002 "), "z"); assert.sameValue("xyz".charAt(-0.99), "x");"# = some true := by kernel_rfl

theorem direct_boxed : checked r#"assert.sameValue((new String("abc")).charAt([1]), "b"); assert.sameValue("abc".codePointAt([]), 97);"# = some true := by kernel_rfl

theorem direct_ends : checked r#"assert.sameValue("hello".substring(4, 1), "ell"); assert.sameValue("hello".slice(4, 1), "");"# = some true := by kernel_rfl

theorem direct_swap : checked r#"assert.sameValue("hello".slice(4, 1), "ell");"# = some false := by kernel_rfl

theorem direct_relative : checked r#"assert.sameValue("hello".slice(-3, -1), "ll"); assert.sameValue("hello".substring(-3, -1), "");"# = some true := by kernel_rfl

theorem direct_omitted : checked r#"assert.sameValue("abc".slice(1, undefined), "bc"); assert.sameValue("abc".slice(1, {valueOf(){return undefined;}}), "");"# = some true := by kernel_rfl

theorem direct_ignored : checked r#"assert.sameValue("abc".charAt(0, Symbol()), "a"); assert.sameValue("abc".substring(1, Infinity, Symbol()), "bc");"# = some true := by kernel_rfl

end JsProof.Test262.StringPosition.Controls

#print axioms JsProof.Test262.StringPosition.Controls.direct_back
#print axioms JsProof.Test262.StringPosition.Controls.direct_wrong_back
#print axioms JsProof.Test262.StringPosition.Controls.direct_units
#print axioms JsProof.Test262.StringPosition.Controls.direct_wrong_point
#print axioms JsProof.Test262.StringPosition.Controls.direct_lone
#print axioms JsProof.Test262.StringPosition.Controls.direct_missing
#print axioms JsProof.Test262.StringPosition.Controls.direct_parsing
#print axioms JsProof.Test262.StringPosition.Controls.direct_boxed
#print axioms JsProof.Test262.StringPosition.Controls.direct_ends
#print axioms JsProof.Test262.StringPosition.Controls.direct_swap
#print axioms JsProof.Test262.StringPosition.Controls.direct_relative
#print axioms JsProof.Test262.StringPosition.Controls.direct_omitted
#print axioms JsProof.Test262.StringPosition.Controls.direct_ignored
