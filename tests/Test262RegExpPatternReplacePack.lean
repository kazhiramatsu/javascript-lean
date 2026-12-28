import Test262RegExpPatternReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPatternReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem pack_ranges : checked r#"var line="x|Ab|cd|!".replace(/(\|)([\w\x81-\xff ]+)(\|)([a-z]{2,3})(\|)/ig,"$4:$2");var want="xcd:Ab!";assert.sameValue(line,want);"# = some true := by kernel_rfl

theorem pack_many : checked r#"assert.sameValue("a1 A2".replace(/(a)(\d)/ig,"[$2:$1]"),"[1:a] [2:A]");"# = some true := by kernel_rfl

theorem pack_url : checked r#"assert.sameValue("x/y.a".replace(/([a-z]\/[a-z])\.([A-Z])/i,"[$2]-$1"),"[a]-x/y");"# = some true := by kernel_rfl

theorem pack_empty : checked r#"assert.sameValue("ab".replace(/(x)?(a)/g,"$2<$1>"),"a<>b");"# = some true := by kernel_rfl

theorem pack_all : checked r#"assert.sameValue("cC".replaceAll(/(c)/gi,"$1$1"),"ccCC");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPatternReplace.Controls

#print axioms JsProof.Test262.RegExpPatternReplace.Controls.pack_ranges
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.pack_many
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.pack_url
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.pack_empty
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.pack_all
