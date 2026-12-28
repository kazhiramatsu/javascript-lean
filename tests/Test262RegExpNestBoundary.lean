import Test262RegExpNest
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNest.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_escape : accepted "var txt = \".\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_quantified : accepted "var txt = \"a?\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_open : accepted "var txt = \"aB3\";\nvar op = \"(?!\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_close : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \"(\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_plus_space : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src + = op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_missing_equal : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<=depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_wrong_expected : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_changed_push : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(src);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var k=0; k<target.length; k++) { assert.sameValue(got[k], target[k], \"row\"); }" = false := by kernel_rfl

theorem excluded_changed_call : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(src);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += RegExp;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(RegExp);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(RegExp);\ntarget.index = 0;\ntarget.input = RegExp;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_bound : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 513;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_cursor : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k\n++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_index : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[0], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_input : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = src;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); }" = false := by kernel_rfl

theorem excluded_tail : accepted "var txt = \"aB3\";\nvar op = \"(\";\nvar endMark = \")\";\nvar src = \"\";\nvar depth = 2;\nfor (var k=0; k<depth; k++) src += op;\nsrc += txt;\nfor (k=0; k<depth; k++) src += endMark;\nvar rx = new RegExp(src);\nvar got = rx.exec(txt);\nvar target = [];\nfor (var k=0; k<=depth; k++) target.push(txt);\ntarget.index = 0;\ntarget.input = txt;\nassert.sameValue(got.length, target.length, \"size\");\nassert.sameValue(got.index, target.index);\nassert.sameValue(got.input, target.input);\nfor (var slot=0; slot<target.length; slot++) { assert.sameValue(got[slot], target[slot], \"row\"); } assert(true);" = false := by kernel_rfl

end JsProof.Test262.RegExpNest.Boundary

#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_quantified
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_open
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_close
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_plus_space
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_missing_equal
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_wrong_expected
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_changed_push
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_changed_call
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_bound
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_cursor
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_input
#print axioms JsProof.Test262.RegExpNest.Boundary.excluded_tail
