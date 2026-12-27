import Test262ForOfAssign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Target.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match read ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false



def special (target : String) :=
  "let async;for(" ++ target ++ " of [12]);assert.sameValue(async,12);"

example : accepted (special "\\u0061sync") = true := by kernel_rfl
example : accepted (special "async") = false := by kernel_rfl

example : accepted (special "(async)") = true := by kernel_rfl
example : accepted (special "\\u0061syncX") = false := by kernel_rfl
example : accepted (special "\\u0061sync" ++ "x;") = false := by kernel_rfl
example : accepted "let async;for(\\u0061syncof [12]);assert.sameValue(async,12);" =
    false := by kernel_rfl

def setterCase (input lhs gap n : String) :=
  "var callCount=0;var iterationCount=0;var iterable={};var x={set attr(_){" ++
  "throw" ++ gap ++ "new Test262Error();}};iterable[Symbol.iterator]=function(){" ++
  "return {next:function(){return {done:false,value:" ++ input ++ "};}," ++
  "return:function(){callCount+=1;}}};assert.throws(Test262Error,function(){for(" ++
  lhs ++ " of iterable){iterationCount+=1;}});" ++
  "assert.sameValue(iterationCount,0,'The loop body is not evaluated');" ++
  "assert.sameValue(callCount," ++ n ++ ",'Iterator is closed');"

example : accepted (setterCase "[true]" "[x.attr]" " " "1") = true := by kernel_rfl
example : accepted (setterCase "34" "x.attr" " " "1") = true := by kernel_rfl
example : accepted (setterCase "34" "[x.attr]" " " "1") = false := by kernel_rfl
example : accepted (setterCase "[34]" "[x.attr]" " " "2") = false := by kernel_rfl
example : accepted (setterCase "[34]" "[x.attr]" "\n" "1") = false := by kernel_rfl

def member (rhs : String) :=
  "var iterCount=0;var x={};for(x.y of ['ok']){assert.sameValue(x.y," ++ rhs ++
  ");iterCount+=1;}assert.sameValue(iterCount,1);"
example : accepted (member "'ok'") = true := by kernel_rfl
example : accepted (member "'bad'") = false := by kernel_rfl
example : (outer .primitive).close blank {} =
    (.raised .typeError,returned (({} : State).emit .outerGetReturn)) := by kernel_rfl


end JsProof.Test262.ForOf.Target.Tests

#print axioms JsProof.Test262.ForOf.Target.Atom
#print axioms JsProof.Test262.ForOf.Target.Field
#print axioms JsProof.Test262.ForOf.Target.key
#print axioms JsProof.Test262.ForOf.Target.receiver
#print axioms JsProof.Test262.ForOf.Target.reason
#print axioms JsProof.Test262.ForOf.Target.Event
#print axioms JsProof.Test262.ForOf.Target.State
#print axioms JsProof.Test262.ForOf.Target.State.emit
#print axioms JsProof.Test262.ForOf.Target.world
#print axioms JsProof.Test262.ForOf.Target.calls
#print axioms JsProof.Test262.ForOf.Target.put
#print axioms JsProof.Test262.ForOf.Target.base
#print axioms JsProof.Test262.ForOf.Target.accessor
#print axioms JsProof.Test262.ForOf.Target.setter_effect
#print axioms JsProof.Test262.ForOf.Target.setter_eval
#print axioms JsProof.Test262.ForOf.Target.start
#print axioms JsProof.Test262.ForOf.Target.fieldWrite
#print axioms JsProof.Test262.ForOf.Target.update
#print axioms JsProof.Test262.ForOf.Target.field_exact
#print axioms JsProof.Test262.ForOf.Target.singleton
#print axioms JsProof.Test262.ForOf.Target.inner
#print axioms JsProof.Test262.ForOf.Target.returned
#print axioms JsProof.Test262.ForOf.Target.outer
#print axioms JsProof.Test262.ForOf.Target.exception
#print axioms JsProof.Test262.ForOf.Target.prepare
#print axioms JsProof.Test262.ForOf.Target.failed
#print axioms JsProof.Test262.ForOf.Target.headPut
#print axioms JsProof.Test262.ForOf.Target.actual_assignment
#print axioms JsProof.Test262.ForOf.Target.body
#print axioms JsProof.Test262.ForOf.Target.engine
#print axioms JsProof.Test262.ForOf.Target.log
#print axioms JsProof.Test262.ForOf.Target.answer
#print axioms JsProof.Test262.ForOf.Target.afterSetter
#print axioms JsProof.Test262.ForOf.Target.recorded
#print axioms JsProof.Test262.ForOf.Target.close_order
#print axioms JsProof.Test262.ForOf.Target.failure
#print axioms JsProof.Test262.ForOf.Target.failure_exact
#print axioms JsProof.Test262.ForOf.Target.retained
#print axioms JsProof.Test262.ForOf.Target.Target
#print axioms JsProof.Test262.ForOf.Target.assign
#print axioms JsProof.Test262.ForOf.Target.assigned
#print axioms JsProof.Test262.ForOf.Target.Single
#print axioms JsProof.Test262.ForOf.Target.single
#print axioms JsProof.Test262.ForOf.Target.complete
#print axioms JsProof.Test262.ForOf.Target.success
#print axioms JsProof.Test262.ForOf.Target.single_exact
#print axioms JsProof.Test262.ForOf.Target.success_exact
#print axioms JsProof.Test262.ForOf.Target.escapedAsync
#print axioms JsProof.Test262.ForOf.Target.piece
#print axioms JsProof.Test262.ForOf.Target.scan
#print axioms JsProof.Test262.ForOf.Target.lex
#print axioms JsProof.Test262.ForOf.Target.Program
#print axioms JsProof.Test262.ForOf.Target.singletonInput
#print axioms JsProof.Test262.ForOf.Target.compare
#print axioms JsProof.Test262.ForOf.Target.asyncField
#print axioms JsProof.Test262.ForOf.Target.yField
#print axioms JsProof.Test262.ForOf.Target.asyncTarget
#print axioms JsProof.Test262.ForOf.Target.ordinaryTarget
#print axioms JsProof.Test262.ForOf.Target.receiverSetup
#print axioms JsProof.Test262.ForOf.Target.factory
#print axioms JsProof.Test262.ForOf.Target.label
#print axioms JsProof.Test262.ForOf.Target.setterRead
#print axioms JsProof.Test262.ForOf.Target.read
#print axioms JsProof.Test262.ForOf.Target.check
#print axioms JsProof.Test262.ForOf.Target.Observed
#print axioms JsProof.Test262.ForOf.Target.check_iff
#print axioms JsProof.Test262.ForOf.Target.Pass
#print axioms JsProof.Test262.ForOf.Target.pass_both
#print axioms JsProof.Test262.ForOf.Target.replay
