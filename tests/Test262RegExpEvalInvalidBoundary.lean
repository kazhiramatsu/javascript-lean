import Test262RegExpEvalInvalid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEvalInvalid.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpEvalInvalid.lexAll s | return false
  return (RegExpEvalInvalid.parse ts).isSome

theorem excluded_assignment : admitted r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("a='q'")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = false := by kernel_rfl
theorem excluded_multiple : admitted r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"q\";\"q\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"try { throw new Test262Error("unexpected" + (new RegExp("", (0,eval)("\"qq\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"qq\"")))); } catch (x) { assert.sameValue(err instanceof SyntaxError, true); }"# = false := by kernel_rfl
theorem excluded_authority : admitted r#"var eval = x;try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"qq\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"try { throw
new Test262Error("unexpected" + (new RegExp("", eval("\"qq\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = false := by kernel_rfl
theorem excluded_after : admitted r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"qq\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }var x = 0;"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("bad")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_assignment
#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_multiple
#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_authority
#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_after
#print axioms JsProof.Test262.RegExpEvalInvalid.Boundary.excluded_unknown

end JsProof.Test262.RegExpEvalInvalid.Boundary
