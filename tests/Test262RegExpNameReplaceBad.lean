import Test262RegExpNameReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNameReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_keep : checked r#"assert.sameValue(/(?<k>q)/[Symbol.replace]("pqr", "$<wrong>"), "p$<wrong>r");"# = some false := by kernel_rfl

theorem bad_order : checked r#"assert.sameValue(/(?<one>.)(?<two>.)/[Symbol.replace]("yx", "$<two>$<one>"), "yx");"# = some false := by kernel_rfl

theorem bad_empty : checked r#"assert.sameValue(/q/[Symbol.replace]("pq", "$<>"), "p");"# = some false := by kernel_rfl

theorem bad_global : checked r#"assert.sameValue(/(?<x>q)/g[Symbol.replace]("qq", "[$<x>]"), "[q]q");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpNameReplace.Controls

#print axioms JsProof.Test262.RegExpNameReplace.Controls.bad_keep
#print axioms JsProof.Test262.RegExpNameReplace.Controls.bad_order
#print axioms JsProof.Test262.RegExpNameReplace.Controls.bad_empty
#print axioms JsProof.Test262.RegExpNameReplace.Controls.bad_global
