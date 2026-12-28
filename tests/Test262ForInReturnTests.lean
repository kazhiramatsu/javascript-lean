import Test262ForInReturn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInReturn.Tests

def accepted (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def guarded (body : String) :=
  "var obj={name:4};var i=0;var result=(function(){for(var x in obj){" ++
  body ++ "}$DONOTEVALUATE()})();assert.sameValue(result,17);assert.sameValue(i,1);"

def recoverCase (ret : String) :=
  guarded ("try{throw new Error();}catch(err){i++;return" ++ ret ++
    "17;$DONOTEVALUATE()}$DONOTEVALUATE()")

example : accepted (recoverCase " ") = true := by kernel_rfl
example : accepted (recoverCase "\n") = false := by kernel_rfl
example : accepted (guarded "i++;return 17;$DONOTEVALUATE();") = true := by kernel_rfl
example : accepted (guarded "i++;return 18;$DONOTEVALUATE();") = false := by kernel_rfl
example : accepted (guarded "i++;return 17;") = false := by kernel_rfl
example : accepted (guarded "i\n++;return 17;$DONOTEVALUATE();") = false := by kernel_rfl
example : accepted (guarded "i++;return 17;$DONOTEVALUATE()i++;") = false := by kernel_rfl
example : accepted (guarded "i++;return 17;$DONOTEVALUATE();" ++ "x;") = false := by kernel_rfl
example : accepted (guarded
  "try{}finally{i++;return 17;$DONOTEVALUATE()}$DONOTEVALUATE()") = true := by kernel_rfl
example : accepted (guarded
  "try{i++;return 17;$DONOTEVALUATE()}catch(err){$DONOTEVALUATE()}$DONOTEVALUATE()") =
    true := by kernel_rfl
example : accepted (guarded
  "try{throw\nnew Error();}catch(err){i++;return 17;$DONOTEVALUATE()}$DONOTEVALUATE()") =
    false := by kernel_rfl
example : (Program.output ⟨.null,.recover,3,3,1⟩).heap.extra.events =
    [.assign (.text name),.caught .ordinary,.increment 0] := by kernel_rfl
example : (Program.output ⟨.null,.cleanup,3,3,1⟩).heap.extra.events =
    [.assign (.text name),.finallyBlock,.increment 0] := by kernel_rfl

end JsProof.Test262.ForInReturn.Tests

#print axioms JsProof.Test262.ForInReturn.Body
#print axioms JsProof.Test262.ForInReturn.Outcome
#print axioms JsProof.Test262.ForInReturn.Outcome.cons
#print axioms JsProof.Test262.ForInReturn.Trace
#print axioms JsProof.Test262.ForInReturn.run
#print axioms JsProof.Test262.ForInReturn.Trace.play
#print axioms JsProof.Test262.ForInReturn.sound
#print axioms JsProof.Test262.ForInReturn.run_iff
#print axioms JsProof.Test262.ForInReturn.Trace.deterministic
#print axioms JsProof.Test262.ForInReturn.Trace.unseen
#print axioms JsProof.Test262.ForInReturn.Trace.once
#print axioms JsProof.Test262.ForInReturn.Trace.short
#print axioms JsProof.Test262.ForInReturn.Trace.exact
#print axioms JsProof.Test262.ForInReturn.continuing
#print axioms JsProof.Test262.ForInReturn.from_walk
#print axioms JsProof.Test262.ForInReturn.Place
#print axioms JsProof.Test262.ForInReturn.poison
#print axioms JsProof.Test262.ForInReturn.leave
#print axioms JsProof.Test262.ForInReturn.region
#print axioms JsProof.Test262.ForInReturn.act
#print axioms JsProof.Test262.ForInReturn.entered
#print axioms JsProof.Test262.ForInReturn.after
#print axioms JsProof.Test262.ForInReturn.returned
#print axioms JsProof.Test262.ForInReturn.post
#print axioms JsProof.Test262.ForInReturn.stops
#print axioms JsProof.Test262.ForInReturn.first_visible
#print axioms JsProof.Test262.ForInReturn.bypass
#print axioms JsProof.Test262.ForInReturn.Program
#print axioms JsProof.Test262.ForInReturn.name
#print axioms JsProof.Test262.ForInReturn.initial
#print axioms JsProof.Test262.ForInReturn.rest
#print axioms JsProof.Test262.ForInReturn.begins
#print axioms JsProof.Test262.ForInReturn.Program.execute
#print axioms JsProof.Test262.ForInReturn.Program.output
#print axioms JsProof.Test262.ForInReturn.Program.valid
#print axioms JsProof.Test262.ForInReturn.Program.trace
#print axioms JsProof.Test262.ForInReturn.Program.ran
#print axioms JsProof.Test262.ForInReturn.Program.correct
#print axioms JsProof.Test262.ForInReturn.endBlock
#print axioms JsProof.Test262.ForInReturn.returnedBlock
#print axioms JsProof.Test262.ForInReturn.caught
#print axioms JsProof.Test262.ForInReturn.recover
#print axioms JsProof.Test262.ForInReturn.attempt
#print axioms JsProof.Test262.ForInReturn.cleanup
#print axioms JsProof.Test262.ForInReturn.direct
#print axioms JsProof.Test262.ForInReturn.parse
#print axioms JsProof.Test262.ForInReturn.profile
#print axioms JsProof.Test262.ForInReturn.check
#print axioms JsProof.Test262.ForInReturn.Pass
#print axioms JsProof.Test262.ForInReturn.pass_both
#print axioms JsProof.Test262.ForInReturn.replay
#print axioms JsProof.Test262.ForInReturn.checked
