import Test262Positive
import TestNegativeControls

set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
namespace JsProof.Test262

private def accepts (s : String) : Bool := Id.run do
  let .ok ts := Lex.lexAll s | return false
  let some ss := Positive.parse ts | return false
  return !ss.isEmpty && ss.all Positive.Statement.check

example : accepts "assert.sameValue(Object.is(+0, -0), false);" = true := by rfl
example : accepts "assert.notSameValue(-0, 0);" = true := by rfl
example : accepts "assert.sameValue(NaN, NaN);" = true := by rfl
example : accepts "assert.sameValue(Number.isInteger(-0), true);" = true := by rfl
example : accepts "assert.sameValue(Number.isNaN(NaN), false);" = false := by rfl
example : accepts "assert.sameValue(+0, -0);" = false := by rfl
example : accepts "assert.sameValue(Object.is(-0e0, -0), true);" = true := by decide +kernel
example : accepts "assert.sameValue(Number.isInteger(6.75), false);" = true := by rfl
example : accepts "assert.sameValue(1.125e2, 112.5);" = true := by rfl
example : accepts "assert.sameValue(1e5000, Infinity);" = false := by rfl
example : accepts "assert(1);" = false := by rfl
example : accepts "assert(true); assert(false);" = false := by rfl
example : accepts "assert(true); f();" = false := by rfl
example : accepts "assert(true); /*" = false := by rfl
example : accepts "assert(true, sideEffect());" = false := by rfl
example : accepts "assert.sameValue(+1n, 1n);" = false := by rfl
example : accepts "assert(!!123456789012345678901);" = false := by rfl
example : accepts "assert(true); throw 1;" = false := by rfl
example : accepts " " = false := by rfl
example : headerOK "// copyright\r\n/*---\nmeta\n---*/" = true := by rfl
example : headerOK "/*/ " = false := by rfl
example : headerOK "// swallow" = false := by rfl
example : headerOK "//\u2028throw 1;\n" = false := by rfl
example : headerOK "/* */ f(); /* */" = false := by rfl
example : script true "x" = Negative.effective true "x" := by rfl
example : Negative.SyntaxError false "0 && 1 ?? true;" :=
  Negative.sound (reason := .mixedLogical) (by rfl)
example : Negative.SyntaxError true "0 ?? 1 || null;" :=
  Negative.sound (reason := .mixedLogical) (by rfl)
example : Negative.SyntaxError false "!1**2;" :=
  Negative.sound (reason := .unaryExponent) (by rfl)
example : Negative.SyntaxError true "eval ??= 1;" :=
  Negative.sound (reason := .invalidAssignment) (by rfl)
example : Negative.check false "eval ??= 1;" = none := by rfl
example : Negative.check true "(1 ?? 2) || true;" = none := by rfl
example : Negative.check false "void 0; f();" = none := by rfl

end JsProof.Test262

#print axioms JsProof.Test262.script
#print axioms JsProof.Test262.headerOK
#print axioms JsProof.Test262.headerOK_eq
#print axioms JsProof.Test262.lexed
#print axioms JsProof.Test262.Harness.strict
#print axioms JsProof.Test262.Harness.same
#print axioms JsProof.Test262.Harness.self
#print axioms JsProof.Test262.Harness.different
#print axioms JsProof.Test262.Harness.same_iff
#print axioms JsProof.Test262.Harness.accepts_iff
#print axioms JsProof.Test262.lexedWith
#print axioms JsProof.Test262.Positive.fraction_iff
#print axioms JsProof.Test262.Positive.parse
#print axioms JsProof.Test262.Positive.Predicate.exact
#print axioms JsProof.Test262.Positive.Expr.evaluates
#print axioms JsProof.Test262.Positive.Evaluates.unique
#print axioms JsProof.Test262.Positive.Statement.check_iff
#print axioms JsProof.Test262.Positive.completes_iff
#print axioms JsProof.Test262.Positive.pass
#print axioms JsProof.Test262.Negative.check
#print axioms JsProof.Test262.Negative.control
#print axioms JsProof.Test262.Negative.lexAll_sound
#print axioms JsProof.Test262.Negative.Lexed.covered
#print axioms JsProof.Test262.Negative.ShortCircuit.separated
#print axioms JsProof.Test262.Negative.inspect_sound
#print axioms JsProof.Test262.Negative.sound
#print axioms JsProof.Test262.Negative.rejects_sound
#print axioms JsProof.Test262.Negative.SyntaxError.excludes
