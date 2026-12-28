import Test262RegExpModifier
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpModifier.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem sources_declared : checked r#"var r=new RegExp("(?i-:x)y");assert(r.test("Xy"));assert(!r.ignoreCase);"# = some true := by kernel_rfl

theorem sources_string : checked r#"var a=new RegExp("(?-s:^.$)", "s");assert(!a.test("\n"));assert(a.dotAll);"# = some true := by kernel_rfl

theorem sources_escape : checked r#"var re=new RegExp("(?i:\\x71)Z");assert(re.test("QZ"));"# = some true := by kernel_rfl

theorem sources_multiple : checked r#"var a=/(?i:x)/;assert(a.test("X"));var b=new RegExp("(?-i:x)","i");assert(!b.test("X"));"# = some true := by kernel_rfl

theorem sources_empty : checked r#"/(?sim-:)/;new RegExp("(?-m:(?s:))","m");"# = some true := by kernel_rfl

theorem sources_global : checked r#"var r=/(?i:k)/g;assert(r.test("K"));assert(!r.test("K"));assert(r.test("K"));assert(r.global);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpModifier.Controls

#print axioms JsProof.Test262.RegExpModifier.Controls.sources_declared
#print axioms JsProof.Test262.RegExpModifier.Controls.sources_string
#print axioms JsProof.Test262.RegExpModifier.Controls.sources_escape
#print axioms JsProof.Test262.RegExpModifier.Controls.sources_multiple
#print axioms JsProof.Test262.RegExpModifier.Controls.sources_empty
#print axioms JsProof.Test262.RegExpModifier.Controls.sources_global
