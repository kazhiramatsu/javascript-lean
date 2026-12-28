import Test262ThrowCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ThrowCall.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def item (op operand name actual want : String) :=
  "var i=8;function adding1(i){i" ++ op ++ ";return i;}try{throw " ++ operand ++ name ++ "(" ++
  actual ++ ");}catch(e){if(e!==" ++ want ++ ")throw new Test262Error('fail'+e);}"

theorem shadow : accepted (item "++" "" "adding1" "4" "5") = true := by kernel_rfl
theorem other : accepted (item "++" "" "adding1" "4" "9") = false := by kernel_rfl
theorem postfixLine : accepted (item "/*\n*/++" "" "adding1" "4" "5") = false := by kernel_rfl
theorem throwLine : accepted (item "++" "\n" "adding1" "4" "5") = false := by kernel_rfl
theorem otherName : accepted (item "++" "" "adding2" "4" "5") = false := by kernel_rfl
theorem otherArity : accepted (item "++" "" "adding1" "4,5" "5") = false := by kernel_rfl
theorem trailing : accepted (item "++" "" "adding1" "4" "5" ++ "i++;") = false := by kernel_rfl

def checkOuter (want : String) :=
  "var i=8;function adding1(){i++;}try{throw (adding1());}catch(e){}if(i!==" ++
  want ++ ")throw new Test262Error('bad'+i);"

theorem fallthrough : accepted (checkOuter "9") = true := by kernel_rfl
theorem unaltered : accepted (checkOuter "8") = false := by kernel_rfl


end JsProof.Test262.ThrowCall.Tests

#print axioms JsProof.Test262.ThrowCall.V
#print axioms JsProof.Test262.ThrowCall.Action
#print axioms JsProof.Test262.ThrowCall.Answer
#print axioms JsProof.Test262.ThrowCall.after
#print axioms JsProof.Test262.ThrowCall.body
#print axioms JsProof.Test262.ThrowCall.enter
#print axioms JsProof.Test262.ThrowCall.leave
#print axioms JsProof.Test262.ThrowCall.invoke
#print axioms JsProof.Test262.ThrowCall.Invoked
#print axioms JsProof.Test262.ThrowCall.invoked_iff
#print axioms JsProof.Test262.ThrowCall.incremented
#print axioms JsProof.Test262.ThrowCall.shadow
#print axioms JsProof.Test262.ThrowCall.global_update
#print axioms JsProof.Test262.ThrowCall.Probe
#print axioms JsProof.Test262.ThrowCall.Trial
#print axioms JsProof.Test262.ThrowCall.Trial.begin
#print axioms JsProof.Test262.ThrowCall.Probe.catches
#print axioms JsProof.Test262.ThrowCall.Probe.confirm
#print axioms JsProof.Test262.ThrowCall.Probe.Matches
#print axioms JsProof.Test262.ThrowCall.trial
#print axioms JsProof.Test262.ThrowCall.Passed
#print axioms JsProof.Test262.ThrowCall.invoked_throw
#print axioms JsProof.Test262.ThrowCall.handled_iff
#print axioms JsProof.Test262.ThrowCall.trial_iff
#print axioms JsProof.Test262.ThrowCall.Program
#print axioms JsProof.Test262.ThrowCall.run
#print axioms JsProof.Test262.ThrowCall.Trace
#print axioms JsProof.Test262.ThrowCall.run_iff
#print axioms JsProof.Test262.ThrowCall.Observed
#print axioms JsProof.Test262.ThrowCall.check
#print axioms JsProof.Test262.ThrowCall.check_iff
#print axioms JsProof.Test262.ThrowCall.lex
#print axioms JsProof.Test262.ThrowCall.initial
#print axioms JsProof.Test262.ThrowCall.bodyOf
#print axioms JsProof.Test262.ThrowCall.thrown
#print axioms JsProof.Test262.ThrowCall.assertion
#print axioms JsProof.Test262.ThrowCall.one
#print axioms JsProof.Test262.ThrowCall.suffix
#print axioms JsProof.Test262.ThrowCall.parse
#print axioms JsProof.Test262.ThrowCall.Pass
#print axioms JsProof.Test262.ThrowCall.pass_both
#print axioms JsProof.Test262.ThrowCall.replay
#print axioms JsProof.Test262.ThrowCall.Tests.shadow
#print axioms JsProof.Test262.ThrowCall.Tests.other
#print axioms JsProof.Test262.ThrowCall.Tests.postfixLine
#print axioms JsProof.Test262.ThrowCall.Tests.throwLine
#print axioms JsProof.Test262.ThrowCall.Tests.otherName
#print axioms JsProof.Test262.ThrowCall.Tests.otherArity
#print axioms JsProof.Test262.ThrowCall.Tests.trailing
#print axioms JsProof.Test262.ThrowCall.Tests.fallthrough
#print axioms JsProof.Test262.ThrowCall.Tests.unaltered
