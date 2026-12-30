import Test262RegExpRangeEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRangeEval.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpRangeEval.lexAll s | none
  let c ← RegExpRangeEval.parse ts
  return RegExpRangeEval.check c

theorem mixed : checked r#"assert.throws(SyntaxError,()=>eval(`/[\\d-a]/u`));
assert.throws(SyntaxError,()=>eval(`/[\\w-\\s]/u`));
assert.throws(SyntaxError,()=>eval(`/[a-\\S]/u`));
assert.throws(SyntaxError,()=>eval(`/[z-a]/u`));
assert.throws(SyntaxError,()=>eval(`/[\\uFFFF-\\W]/u`));"# = some true := by kernel_rfl
theorem left_class : checked r#"assert.throws(SyntaxError,()=>eval(`/[\\d-z]/u`));"# = some true := by kernel_rfl
theorem right_class : checked r#"assert.throws(SyntaxError,()=>eval(`/[\\u0041-\\W]/u`));"# = some true := by kernel_rfl
theorem backwards : checked r#"assert.throws(SyntaxError,()=>eval(`/[\\u0043-A]/u`));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpRangeEval.Ordinary.mixed
#print axioms JsProof.Test262.RegExpRangeEval.Ordinary.left_class
#print axioms JsProof.Test262.RegExpRangeEval.Ordinary.right_class
#print axioms JsProof.Test262.RegExpRangeEval.Ordinary.backwards

end JsProof.Test262.RegExpRangeEval.Ordinary
