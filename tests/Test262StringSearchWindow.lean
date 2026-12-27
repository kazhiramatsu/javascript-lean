import Test262StringSearch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSearch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem window_overlap : checked r#"assert.sameValue("ababa".indexOf("aba",1),2); assert.sameValue("ababa".lastIndexOf("aba",1),0);"# = some true := by kernel_rfl

theorem window_wrong_overlap : checked r#"assert.sameValue("ababa".indexOf("aba",1),-1);"# = some false := by kernel_rfl

theorem window_not_found : checked r#"assert.sameValue("abc".indexOf("abcd"),-1); assert.sameValue("abc".lastIndexOf("ac"),-1);"# = some true := by kernel_rfl

theorem window_empty : checked r#"assert.sameValue("abc".indexOf("",Infinity),3); assert.sameValue("abc".lastIndexOf("",-1),0); assert("abc".includes("",Infinity));"# = some true := by kernel_rfl

theorem window_length : checked r#"var words="lean"; assert(words.endsWith("an",words.length)); assert.sameValue(words.includes("n",words.length+1),false); assert(words.startsWith("an",words.length-2));"# = some true := by kernel_rfl

theorem window_impossible : checked r#"assert.sameValue("abc".endsWith("bc",1),false); assert.sameValue("abc".startsWith("abc",1),false);"# = some true := by kernel_rfl

theorem window_empty_at_zero : checked r#"assert("abc".endsWith("",-Infinity)); assert("abc".startsWith("",Infinity));"# = some true := by kernel_rfl

theorem window_empty_bad : checked r#"assert.sameValue("abc".includes("",Infinity),false);"# = some false := by kernel_rfl

theorem window_nan : checked r#"assert.sameValue("abca".indexOf("a",NaN),0); assert.sameValue("abca".lastIndexOf("a",NaN),3);"# = some true := by kernel_rfl

theorem window_bad_nan : checked r#"assert.sameValue("abca".lastIndexOf("a",NaN),0);"# = some false := by kernel_rfl

theorem window_utf16 : checked r#"assert.sameValue("a\uD834\uDD1Eb".indexOf("b"),3); assert("a\uD834\uDD1Eb".startsWith("\uDD1E",2));"# = some true := by kernel_rfl

theorem window_coerce : checked r#"assert.sameValue("abab".indexOf("ab",Object("1.9")),2); assert.sameValue("--0--".indexOf(Object(0n)),2);"# = some true := by kernel_rfl

theorem window_omitted : checked r#"assert("a".endsWith("a",undefined)); assert.sameValue("a".endsWith("a",{valueOf(){return undefined;}}),false);"# = some true := by kernel_rfl

end JsProof.Test262.StringSearch.Controls

#print axioms JsProof.Test262.StringSearch.Controls.window_overlap
#print axioms JsProof.Test262.StringSearch.Controls.window_wrong_overlap
#print axioms JsProof.Test262.StringSearch.Controls.window_not_found
#print axioms JsProof.Test262.StringSearch.Controls.window_empty
#print axioms JsProof.Test262.StringSearch.Controls.window_length
#print axioms JsProof.Test262.StringSearch.Controls.window_impossible
#print axioms JsProof.Test262.StringSearch.Controls.window_empty_at_zero
#print axioms JsProof.Test262.StringSearch.Controls.window_empty_bad
#print axioms JsProof.Test262.StringSearch.Controls.window_nan
#print axioms JsProof.Test262.StringSearch.Controls.window_bad_nan
#print axioms JsProof.Test262.StringSearch.Controls.window_utf16
#print axioms JsProof.Test262.StringSearch.Controls.window_coerce
#print axioms JsProof.Test262.StringSearch.Controls.window_omitted
