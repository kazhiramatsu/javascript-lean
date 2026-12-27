import Test262RegExpExecArguments
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpExecArguments.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem calls_line : checked r#"var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;}
return stream.next();}var a0=['ab'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);"# = some true := by kernel_rfl

theorem calls_multiple : checked r#"var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;};return stream.next();}var a0=[''];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);var a1=['cd'];r=take(a1);assert.sameValue(r.value,a1);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);"# = some true := by kernel_rfl

theorem calls_literal : checked r#"var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;};return stream.next();}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],'abcde');assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],'abcde');assert.sameValue(steps,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpExecArguments.Controls

#print axioms JsProof.Test262.RegExpExecArguments.Controls.calls_line
#print axioms JsProof.Test262.RegExpExecArguments.Controls.calls_multiple
#print axioms JsProof.Test262.RegExpExecArguments.Controls.calls_literal
