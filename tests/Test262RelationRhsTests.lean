import Test262RelationRhs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RelationRhs.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def source (expr ctor : String) :=
  "let caught=null;class C{#field;constructor(){try{#field in " ++ expr ++ ";}catch(error){caught=error;}}}new C();assert.notSameValue(caught,null);assert.sameValue(caught.constructor," ++ ctor ++ ");"

theorem rightShiftOperand : test (source "{} << 31" "TypeError") = true := by kernel_rfl
theorem wrongShift : test (source "{} << 7" "ReferenceError") = false := by kernel_rfl
theorem noError : test (source "{}" "TypeError") = false := by kernel_rfl
theorem wrongReference : test (source "test262unresolvable" "TypeError") = false := by kernel_rfl
theorem boundReceiver : test (source "caught" "ReferenceError") = false := by kernel_rfl
theorem arbitraryIdentifier : test (source "maybeBound" "ReferenceError") = false := by kernel_rfl
theorem unknownSuffix : test (source "{} << 4;0" "TypeError") = false := by kernel_rfl
theorem hiddenShift : test (source "/*#field in {}*/{} << 2" "TypeError") = true := by kernel_rfl

end JsProof.Test262.RelationRhs.Tests

#print axioms JsProof.Test262.RelationRhs.stringify
#print axioms JsProof.Test262.RelationRhs.identity
#print axioms JsProof.Test262.RelationRhs.realm
#print axioms JsProof.Test262.RelationRhs.input
#print axioms JsProof.Test262.RelationRhs.receiver
#print axioms JsProof.Test262.RelationRhs.operations
#print axioms JsProof.Test262.RelationRhs.first
#print axioms JsProof.Test262.RelationRhs.label
#print axioms JsProof.Test262.RelationRhs.lookup_order
#print axioms JsProof.Test262.RelationRhs.toPrimitive
#print axioms JsProof.Test262.RelationRhs.converted
#print axioms JsProof.Test262.RelationRhs.invalid_numeric_text
#print axioms JsProof.Test262.RelationRhs.nan_shift
#print axioms JsProof.Test262.RelationRhs.shift
#print axioms JsProof.Test262.RelationRhs.always_zero
#print axioms JsProof.Test262.RelationRhs.lex
#print axioms JsProof.Test262.RelationRhs.Operand
#print axioms JsProof.Test262.RelationRhs.Fault
#print axioms JsProof.Test262.RelationRhs.Program
#print axioms JsProof.Test262.RelationRhs.unbound
#print axioms JsProof.Test262.RelationRhs.fresh
#print axioms JsProof.Test262.RelationRhs.rhs
#print axioms JsProof.Test262.RelationRhs.parse
#print axioms JsProof.Test262.RelationRhs.start
#print axioms JsProof.Test262.RelationRhs.prepared
#print axioms JsProof.Test262.RelationRhs.Input
#print axioms JsProof.Test262.RelationRhs.Answer
#print axioms JsProof.Test262.RelationRhs.operand
#print axioms JsProof.Test262.RelationRhs.apply
#print axioms JsProof.Test262.RelationRhs.evaluate
#print axioms JsProof.Test262.RelationRhs.shift_throws
#print axioms JsProof.Test262.RelationRhs.unresolved
#print axioms JsProof.Test262.RelationRhs.prototype
#print axioms JsProof.Test262.RelationRhs.constructor
#print axioms JsProof.Test262.RelationRhs.observe
#print axioms JsProof.Test262.RelationRhs.exact_error
#print axioms JsProof.Test262.RelationRhs.check
#print axioms JsProof.Test262.RelationRhs.Effects
#print axioms JsProof.Test262.RelationRhs.check_iff
#print axioms JsProof.Test262.RelationRhs.Pass
#print axioms JsProof.Test262.RelationRhs.pass_both
#print axioms JsProof.Test262.RelationRhs.replay
#print axioms JsProof.Test262.RelationRhs.expected_shift
#print axioms JsProof.Test262.RelationRhs.expected_missing
#print axioms JsProof.Test262.RelationRhs.Tests.rightShiftOperand
#print axioms JsProof.Test262.RelationRhs.Tests.wrongShift
#print axioms JsProof.Test262.RelationRhs.Tests.noError
#print axioms JsProof.Test262.RelationRhs.Tests.wrongReference
#print axioms JsProof.Test262.RelationRhs.Tests.boundReceiver
#print axioms JsProof.Test262.RelationRhs.Tests.arbitraryIdentifier
#print axioms JsProof.Test262.RelationRhs.Tests.unknownSuffix
#print axioms JsProof.Test262.RelationRhs.Tests.hiddenShift
