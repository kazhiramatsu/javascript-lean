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

theorem getter_before : checked r#"var rx = /x/; Object.defineProperty(rx, Symbol.match, {get: function () { rx.compile("z"); }}); var out = rx[Symbol.split]("zx"); assert.sameValue(out.length, 2); assert.sameValue(out[0], ""); assert.sameValue(out[1], "x");"# = some true := by kernel_rfl

theorem getter_adjacent : checked r#"var rx = /x/; Object.defineProperty(rx, Symbol.match, {get: function () { rx.compile("z"); }}); var out = rx[Symbol.split]("xzz"); assert.sameValue(out.length, 3); assert.sameValue(out[0], "x"); assert.sameValue(out[1], ""); assert.sameValue(out[2], "");"# = some true := by kernel_rfl

theorem getter_pair : checked r#"var rx = /z/; Object.defineProperty(rx, Symbol.match, {get: function () { rx.compile("azbq"); }}); var out = rx[Symbol.split]("azb"); assert.sameValue(out.length, 1); assert.sameValue(out[0], "azb");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileSplit.Controls

#print axioms JsProof.Test262.RegExpCompileSplit.Controls.getter_before
#print axioms JsProof.Test262.RegExpCompileSplit.Controls.getter_adjacent
#print axioms JsProof.Test262.RegExpCompileSplit.Controls.getter_pair
