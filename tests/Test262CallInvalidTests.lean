import Test262CallInvalid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallInvalid.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def sample (s k : String) :=
  "try{" ++ s ++ ";throw new Test262Error('unexpected')}catch(e){if((e instanceof " ++ k ++
  ")!==true){throw new Test262Error('different'+(e));}}"

theorem absent : test (sample "new x" "ReferenceError" ++ sample "x(1,2,3)" "ReferenceError") = true :=
  by kernel_rfl
theorem across : test (sample "x()" "TypeError" ++ sample "var x=new String('ok');new x" "TypeError") = true :=
  by kernel_rfl
theorem primitive : test (sample "new false()" "TypeError" ++ sample "new Number(1)()" "TypeError") = true :=
  by kernel_rfl

theorem wrongError : test (sample "new null" "ReferenceError") = false := by kernel_rfl
theorem changedBinding : test (sample "x()" "ReferenceError" ++ sample "var x=true;x()" "TypeError") = false :=
  by kernel_rfl
theorem nested : test (sample "new new Math()" "TypeError") = true := by kernel_rfl
theorem early : test (sample "var x=new Math();new x()" "TypeError") = true := by kernel_rfl
theorem noHandler : test "try{x();}catch(e){}" = false := by kernel_rfl
theorem empty : test "" = false := by kernel_rfl
theorem noTrace : test (sample "new Number(1)" "TypeError") = false := by kernel_rfl
theorem missingTerminator : test (sample "x(" "ReferenceError") = false := by kernel_rfl
theorem suffix : test (sample "new this" "TypeError" ++ "Math();") = false := by kernel_rfl

end JsProof.Test262.CallInvalid.Tests

#print axioms JsProof.Objects.CallSequence.Constructors
#print axioms JsProof.Objects.CallSequence.allocate
#print axioms JsProof.Objects.CallSequence.Allocated
#print axioms JsProof.Objects.CallSequence.construct
#print axioms JsProof.Objects.CallSequence.Constructed
#print axioms JsProof.Objects.CallSequence.allocate_iff
#print axioms JsProof.Objects.CallSequence.construct_iff
#print axioms JsProof.Objects.CallSequence.captured
#print axioms JsProof.Objects.CallSequence.rejected
#print axioms JsProof.Objects.CallSequence.constructorThrow
#print axioms JsProof.Objects.CallSequence.argumentThrow
#print axioms JsProof.Objects.CallSequence.newTarget
#print axioms JsProof.Test262.CallInvalid.V
#print axioms JsProof.Test262.CallInvalid.Tokens
#print axioms JsProof.Test262.CallInvalid.lex
#print axioms JsProof.Test262.CallInvalid.Subject
#print axioms JsProof.Test262.CallInvalid.Expression
#print axioms JsProof.Test262.CallInvalid.Attempt
#print axioms JsProof.Test262.CallInvalid.Program
#print axioms JsProof.Test262.CallInvalid.Read.boxedType
#print axioms JsProof.Test262.CallInvalid.Read.subject
#print axioms JsProof.Test262.CallInvalid.Read.values
#print axioms JsProof.Test262.CallInvalid.Read.args
#print axioms JsProof.Test262.CallInvalid.Read.call
#print axioms JsProof.Test262.CallInvalid.Read.construct
#print axioms JsProof.Test262.CallInvalid.Read.expression
#print axioms JsProof.Test262.CallInvalid.Read.braced
#print axioms JsProof.Test262.CallInvalid.Read.failure
#print axioms JsProof.Test262.CallInvalid.Read.attempt
#print axioms JsProof.Test262.CallInvalid.Read.attempts
#print axioms JsProof.Test262.CallInvalid.parse
#print axioms JsProof.Test262.CallInvalid.normal
#print axioms JsProof.Test262.CallInvalid.lookup
#print axioms JsProof.Test262.CallInvalid.boxed
#print axioms JsProof.Test262.CallInvalid.allocate
#print axioms JsProof.Test262.CallInvalid.ctors
#print axioms JsProof.Test262.CallInvalid.calls
#print axioms JsProof.Test262.CallInvalid.asObject
#print axioms JsProof.Test262.CallInvalid.subject
#print axioms JsProof.Test262.CallInvalid.args
#print axioms JsProof.Test262.CallInvalid.invoke
#print axioms JsProof.Test262.CallInvalid.Invoked
#print axioms JsProof.Test262.CallInvalid.invoke_iff
#print axioms JsProof.Test262.CallInvalid.failedInitializer
#print axioms JsProof.Test262.CallInvalid.wrapper
#print axioms JsProof.Test262.CallInvalid.assignInitial
#print axioms JsProof.Test262.CallInvalid.initialized
#print axioms JsProof.Test262.CallInvalid.trigger
#print axioms JsProof.Test262.CallInvalid.Triggered
#print axioms JsProof.Test262.CallInvalid.trigger_iff
#print axioms JsProof.Test262.CallInvalid.failed_before_write
#print axioms JsProof.Test262.CallInvalid.reference_error
#print axioms JsProof.Test262.CallInvalid.caught
#print axioms JsProof.Test262.CallInvalid.required
#print axioms JsProof.Test262.CallInvalid.attempt
#print axioms JsProof.Test262.CallInvalid.Accepted
#print axioms JsProof.Test262.CallInvalid.handler
#print axioms JsProof.Test262.CallInvalid.attempt_iff
#print axioms JsProof.Test262.CallInvalid.prepare
#print axioms JsProof.Test262.CallInvalid.hoisted
#print axioms JsProof.Test262.CallInvalid.run
#print axioms JsProof.Test262.CallInvalid.Runs
#print axioms JsProof.Test262.CallInvalid.run_iff
#print axioms JsProof.Test262.CallInvalid.every
#print axioms JsProof.Test262.CallInvalid.succeeds
#print axioms JsProof.Test262.CallInvalid.check
#print axioms JsProof.Test262.CallInvalid.Effects
#print axioms JsProof.Test262.CallInvalid.succeeds_iff
#print axioms JsProof.Test262.CallInvalid.check_iff
#print axioms JsProof.Test262.CallInvalid.Pass
#print axioms JsProof.Test262.CallInvalid.pass_both
#print axioms JsProof.Test262.CallInvalid.replay
#print axioms JsProof.Test262.CallInvalid.Tests.absent
#print axioms JsProof.Test262.CallInvalid.Tests.across
#print axioms JsProof.Test262.CallInvalid.Tests.primitive
#print axioms JsProof.Test262.CallInvalid.Tests.wrongError
#print axioms JsProof.Test262.CallInvalid.Tests.changedBinding
#print axioms JsProof.Test262.CallInvalid.Tests.nested
#print axioms JsProof.Test262.CallInvalid.Tests.early
#print axioms JsProof.Test262.CallInvalid.Tests.noHandler
#print axioms JsProof.Test262.CallInvalid.Tests.empty
#print axioms JsProof.Test262.CallInvalid.Tests.noTrace
#print axioms JsProof.Test262.CallInvalid.Tests.missingTerminator
#print axioms JsProof.Test262.CallInvalid.Tests.suffix
