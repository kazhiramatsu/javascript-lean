import Test262TryErrors
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryErrors.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def sample (expr expected : String) :=
  "try{throw " ++ expr ++ ";}catch(e){if(e.toString()!=='" ++ expected ++
    "')throw new Test262Error('wrong'+e);}"

theorem rendered : accepted (sample "SyntaxError(1)" "SyntaxError: 1") = true := by kernel_rfl
theorem constructor : accepted (sample "new URIError('','a','b')" "URIError") = true := by kernel_rfl
theorem wrongType : accepted (sample "new TypeError('bad')" "Error: bad") = false := by kernel_rfl
theorem badNumber : accepted (sample "TypeError(2)" "TypeError: 1") = false := by kernel_rfl
theorem unsupportedOptions :
    accepted (sample "URIError('u',{cause:1},'1')" "URIError: u") = false := by kernel_rfl
theorem wrongLine : accepted (sample "/*\n*/Error('t')" "Error: t") = false := by kernel_rfl
theorem noSuffix : accepted (sample "Error('')" "Error" ++ "err;") = false := by kernel_rfl

def withCleanup (want : String) :=
  "var fin=0;" ++ sample "Error('v')" "Error: v" ++ "finally{fin=5;}if(fin!==" ++
    want ++ ")throw new Test262Error('fail');"

theorem finalWrites : accepted (withCleanup "5") = true := by kernel_rfl
theorem forgot : accepted (withCleanup "0") = false := by kernel_rfl


end JsProof.Test262.TryErrors.Tests

#print axioms JsProof.Test262.TryErrors.Argument
#print axioms JsProof.Test262.TryErrors.Argument.convert
#print axioms JsProof.Test262.TryErrors.number_text
#print axioms JsProof.Test262.TryErrors.Invocation
#print axioms JsProof.Test262.TryErrors.Invocation.create
#print axioms JsProof.Test262.TryErrors.extra_strings
#print axioms JsProof.Test262.TryErrors.direct
#print axioms JsProof.Test262.TryErrors.creates
#print axioms JsProof.Test262.TryErrors.calls
#print axioms JsProof.Test262.TryErrors.ops
#print axioms JsProof.Test262.TryErrors.toString
#print axioms JsProof.Test262.TryErrors.converted
#print axioms JsProof.Test262.TryErrors.Mark
#print axioms JsProof.Test262.TryErrors.State
#print axioms JsProof.Test262.TryErrors.Last
#print axioms JsProof.Test262.TryErrors.Trial
#print axioms JsProof.Test262.TryErrors.Trial.start
#print axioms JsProof.Test262.TryErrors.Trial.attempt
#print axioms JsProof.Test262.TryErrors.Trial.handler
#print axioms JsProof.Test262.TryErrors.Trial.finish
#print axioms JsProof.Test262.TryErrors.Trial.observe
#print axioms JsProof.Test262.TryErrors.trial
#print axioms JsProof.Test262.TryErrors.Passed
#print axioms JsProof.Test262.TryErrors.trial_iff
#print axioms JsProof.Test262.TryErrors.Trial.commit
#print axioms JsProof.Test262.TryErrors.cleanup_iff
#print axioms JsProof.Test262.TryErrors.Consumed
#print axioms JsProof.Test262.TryErrors.consumed_iff
#print axioms JsProof.Test262.TryErrors.Passed.last
#print axioms JsProof.Test262.TryErrors.Passed.observes
#print axioms JsProof.Test262.TryErrors.Program
#print axioms JsProof.Test262.TryErrors.run
#print axioms JsProof.Test262.TryErrors.Trace
#print axioms JsProof.Test262.TryErrors.run_iff
#print axioms JsProof.Test262.TryErrors.Trace.member
#print axioms JsProof.Test262.TryErrors.Observed
#print axioms JsProof.Test262.TryErrors.check
#print axioms JsProof.Test262.TryErrors.check_iff
#print axioms JsProof.Test262.TryErrors.lex
#print axioms JsProof.Test262.TryErrors.argument
#print axioms JsProof.Test262.TryErrors.invocation
#print axioms JsProof.Test262.TryErrors.after
#print axioms JsProof.Test262.TryErrors.mark
#print axioms JsProof.Test262.TryErrors.one
#print axioms JsProof.Test262.TryErrors.tail
#print axioms JsProof.Test262.TryErrors.parse
#print axioms JsProof.Test262.TryErrors.Pass
#print axioms JsProof.Test262.TryErrors.pass_both
#print axioms JsProof.Test262.TryErrors.replay
#print axioms JsProof.Test262.TryErrors.Tests.rendered
#print axioms JsProof.Test262.TryErrors.Tests.constructor
#print axioms JsProof.Test262.TryErrors.Tests.wrongType
#print axioms JsProof.Test262.TryErrors.Tests.badNumber
#print axioms JsProof.Test262.TryErrors.Tests.unsupportedOptions
#print axioms JsProof.Test262.TryErrors.Tests.wrongLine
#print axioms JsProof.Test262.TryErrors.Tests.noSuffix
#print axioms JsProof.Test262.TryErrors.Tests.finalWrites
#print axioms JsProof.Test262.TryErrors.Tests.forgot
