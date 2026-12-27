import Test262RegExpExecArguments
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecArguments.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_postfix : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps\n++;return held;};return stream.next();}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);" = false := by kernel_rfl

theorem excluded_line : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;}return stream.next();}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);" = false := by kernel_rfl

theorem excluded_parameter : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(steps){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return steps;};return stream.next();}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function RegExp(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;};return stream.next();}var a0=['xy'];var r=RegExp(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=RegExp(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);" = false := by kernel_rfl

theorem excluded_index : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;};return stream.next();}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[1],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);" = false := by kernel_rfl

theorem excluded_arguments : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=sample;steps++;return held;};return stream.next();}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);" = false := by kernel_rfl

theorem excluded_next : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;};return stream.next(8);}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);" = false := by kernel_rfl

theorem excluded_late : accepted "var re=/./g;var sample='abcde';var stream=re[Symbol.matchAll](sample);var seen,steps;function take(held){seen=undefined;steps=0;RegExp.prototype.exec=function(){seen=arguments;steps++;return held;};return stream.next();}var a0=['xy'];var r=take(a0);assert.sameValue(r.value,a0);assert(!r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);r=take(null);assert.sameValue(r.value,undefined);assert(r.done);assert.sameValue(seen.length,1);assert.sameValue(seen[0],sample);assert.sameValue(steps,1);take(null);" = false := by kernel_rfl

end JsProof.Test262.RegExpExecArguments.Boundary

#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_parameter
#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_arguments
#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_next
#print axioms JsProof.Test262.RegExpExecArguments.Boundary.excluded_late
