import Test262RegExpLegacyParts
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyParts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem block_control : checked r#"var observed;
observed = /[\c2]/.exec("\x12"); assert.sameValue(observed[0], "\x12");
observed = /\c2/.exec("\x12"); assert.sameValue(observed, null);
observed = /\c3/.exec("\x13"); assert.sameValue(observed, null);
observed = /[\c_]+/.exec("\x1f\x1f"); assert.sameValue(observed[0], "\x1f\x1f");"# = some true := by kernel_rfl

theorem block_octal : checked r#"assert.sameValue(/\205/.exec("\x85")[0], "\x85"); var piece = /(x)\1/.exec("yxx"); assert.sameValue(piece[0], "xx");"# = some true := by kernel_rfl

theorem block_lookahead : checked r#"var result; result = /.(?=p){3,}?/.exec("app"); assert.sameValue(result[0], "a"); result = /[a-c](?!p){2,3}/.exec("apcb"); assert.sameValue(result[0], "c");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyParts.Controls

#print axioms JsProof.Test262.RegExpLegacyParts.Controls.block_control
#print axioms JsProof.Test262.RegExpLegacyParts.Controls.block_octal
#print axioms JsProof.Test262.RegExpLegacyParts.Controls.block_lookahead
