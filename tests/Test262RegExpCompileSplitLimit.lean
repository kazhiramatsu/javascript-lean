import Test262RegExpCompileSplit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileSplit.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem limit_after : checked r#"var rx = /x/; var bound = {valueOf: function () { rx.compile("z"); return -1; }}; var out = rx[Symbol.split]("zx", bound); assert.sameValue(out.length, 2); assert.sameValue(out[0], "z"); assert.sameValue(out[1], "");"# = some true := by kernel_rfl

theorem limit_zero : checked r#"var rx = /x/; var bound = {valueOf: function () { rx.compile("z"); return 0; }}; var out = rx[Symbol.split]("zx", bound); assert.sameValue(out.length, 0);"# = some true := by kernel_rfl

theorem limit_one : checked r#"var rx = /x/; var bound = {valueOf: function () { rx.compile("z"); return 1; }}; var out = rx[Symbol.split]("<x>", bound); assert.sameValue(out.length, 1); assert.sameValue(out[0], "<");"# = some true := by kernel_rfl

theorem limit_empty : checked r#"var rx = /x/; var bound = {valueOf: function () { rx.compile("z"); return 5; }}; var out = rx[Symbol.split]("", bound); assert.sameValue(out.length, 1); assert.sameValue(out[0], "");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileSplit.Controls

#print axioms JsProof.Test262.RegExpCompileSplit.Controls.limit_after
#print axioms JsProof.Test262.RegExpCompileSplit.Controls.limit_zero
#print axioms JsProof.Test262.RegExpCompileSplit.Controls.limit_one
#print axioms JsProof.Test262.RegExpCompileSplit.Controls.limit_empty
