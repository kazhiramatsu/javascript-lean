import Test262EvalSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalSyntax.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

theorem noOuterLoop :
    accepts "try{for(var i=0;i<=1;i++){for(var j=0;j<=1;j++){eval('break');}}throw new Test262Error(''+(eval('break')));}catch(e){if((e instanceof SyntaxError)!==true){throw new Test262Error(''+(e));}}" =
      true := by kernel_rfl

theorem lineBeforeUpdate :
    accepts "var x;assert.throws(SyntaxError,function(){(0,eval)('x=8;x\\u000A++');});" =
      true := by kernel_rfl

theorem validPostfix :
    accepts "var x;assert.throws(SyntaxError,function(){eval('x=8;x++');});" = false :=
  by kernel_rfl

theorem updateWithOperand :
    accepts "var x;assert.throws(SyntaxError,function(){eval('x=8;x\\n++x');});" = false :=
  by kernel_rfl

theorem callerFunction :
    accepts "function f(){eval('return');};try{f();throw new Test262Error(''+(f()));}catch(e){if((e instanceof SyntaxError)!==true){throw new Test262Error(''+e);}}" =
      true := by kernel_rfl

theorem incompleteOnly :
    accepts "assert.throws(SyntaxError,function(){eval('for(;false;);');});" =
      false := by kernel_rfl

theorem missingBody :
    accepts "assert.throws(SyntaxError,function(){eval('for( ; false ; )');});" =
      true := by kernel_rfl

theorem wrongConstructor :
    accepts "assert.throws(TypeError,function(){eval('break;');});" = false := by kernel_rfl

theorem unsupportedInner :
    accepts "assert.throws(SyntaxError,function(){eval('return; broken');});" =
      false := by kernel_rfl

theorem noFallback :
    accepts "assert.throws(SyntaxError,function(){eval('@@@');});" = false := by kernel_rfl

theorem noOuterTail :
    accepts "assert.throws(SyntaxError,function(){eval('break;');}); throw 1;" = false :=
  by kernel_rfl

theorem repeated :
    accepts "assert.throws(SyntaxError,function(){eval('break');});assert.throws(SyntaxError,function(){eval('continue');});" = true := by kernel_rfl

theorem evaluatedTarget :
    accepts "var value;try{value=(0,eval)('continue;');throw new Test262Error(''+value);}catch(e){if((e instanceof SyntaxError)!==true){throw new Test262Error(''+e);}}" = true :=
  by kernel_rfl

theorem callbackLoop :
    accepts "assert.throws(SyntaxError,function(){for(var i=0;i<=1;i++){(0,eval)('break');throw new Test262Error('A');}throw new Test262Error('B');});" = true := by kernel_rfl

theorem empty : accepts "var x;" = false := by kernel_rfl

end JsProof.Test262.EvalSyntax.Tests

#print axioms JsProof.Test262.EvalSyntax.Jump
#print axioms JsProof.Test262.EvalSyntax.Context
#print axioms JsProof.Test262.EvalSyntax.Context.allows
#print axioms JsProof.Test262.EvalSyntax.evalScript
#print axioms JsProof.Test262.EvalSyntax.no_outer_target
#print axioms JsProof.Test262.EvalSyntax.lexical_only
#print axioms JsProof.Test262.EvalSyntax.Candidate
#print axioms JsProof.Test262.EvalSyntax.Violation
#print axioms JsProof.Test262.EvalSyntax.rejected
#print axioms JsProof.Test262.EvalSyntax.rejected_iff
#print axioms JsProof.Test262.EvalSyntax.recognize
#print axioms JsProof.Test262.EvalSyntax.diagnose
#print axioms JsProof.Test262.EvalSyntax.Evidence
#print axioms JsProof.Test262.EvalSyntax.evidence
#print axioms JsProof.Test262.EvalSyntax.decode
#print axioms JsProof.Test262.EvalSyntax.engine
#print axioms JsProof.Test262.EvalSyntax.perform_iff
#print axioms JsProof.Test262.EvalSyntax.no_execution
#print axioms JsProof.Test262.EvalSyntax.Shell
#print axioms JsProof.Test262.EvalSyntax.Shell.context
#print axioms JsProof.Test262.EvalSyntax.Shell.throwsCheck
#print axioms JsProof.Test262.EvalSyntax.Task
#print axioms JsProof.Test262.EvalSyntax.Program
#print axioms JsProof.Test262.EvalSyntax.State
#print axioms JsProof.Test262.EvalSyntax.State.set
#print axioms JsProof.Test262.EvalSyntax.State.reserve
#print axioms JsProof.Test262.EvalSyntax.Program.start
#print axioms JsProof.Test262.EvalSyntax.callable
#print axioms JsProof.Test262.EvalSyntax.available
#print axioms JsProof.Test262.EvalSyntax.declared
#print axioms JsProof.Test262.EvalSyntax.Counter
#print axioms JsProof.Test262.EvalSyntax.Counter.write
#print axioms JsProof.Test262.EvalSyntax.Counter.read
#print axioms JsProof.Test262.EvalSyntax.wrote
#print axioms JsProof.Test262.EvalSyntax.Counter.test
#print axioms JsProof.Test262.EvalSyntax.Counter.advance
#print axioms JsProof.Test262.EvalSyntax.entered
#print axioms JsProof.Test262.EvalSyntax.Shell.before
#print axioms JsProof.Test262.EvalSyntax.initialLoop
#print axioms JsProof.Test262.EvalSyntax.Action
#print axioms JsProof.Test262.EvalSyntax.State.error
#print axioms JsProof.Test262.EvalSyntax.State.raised
#print axioms JsProof.Test262.EvalSyntax.attempt
#print axioms JsProof.Test262.EvalSyntax.loop
#print axioms JsProof.Test262.EvalSyntax.firstRound
#print axioms JsProof.Test262.EvalSyntax.requireThrow
#print axioms JsProof.Test262.EvalSyntax.pending
#print axioms JsProof.Test262.EvalSyntax.protect
#print axioms JsProof.Test262.EvalSyntax.propagate
#print axioms JsProof.Test262.EvalSyntax.assigned_only_on_success
#print axioms JsProof.Test262.EvalSyntax.loop_skips
#print axioms JsProof.Test262.EvalSyntax.leave
#print axioms JsProof.Test262.EvalSyntax.protected_throw
#print axioms JsProof.Test262.EvalSyntax.raises
#print axioms JsProof.Test262.EvalSyntax.bypass
#print axioms JsProof.Test262.EvalSyntax.no_store
#print axioms JsProof.Test262.EvalSyntax.seen
#print axioms JsProof.Test262.EvalSyntax.Accepted
#print axioms JsProof.Test262.EvalSyntax.seen_iff
#print axioms JsProof.Test262.EvalSyntax.Event
#print axioms JsProof.Test262.EvalSyntax.Task.after
#print axioms JsProof.Test262.EvalSyntax.step
#print axioms JsProof.Test262.EvalSyntax.Checked
#print axioms JsProof.Test262.EvalSyntax.step_iff
#print axioms JsProof.Test262.EvalSyntax.Checked.preserved
#print axioms JsProof.Test262.EvalSyntax.Checked.globalLoop
#print axioms JsProof.Test262.EvalSyntax.Checked.beforeAssignment
#print axioms JsProof.Test262.EvalSyntax.run
#print axioms JsProof.Test262.EvalSyntax.Sequence
#print axioms JsProof.Test262.EvalSyntax.run_iff
#print axioms JsProof.Test262.EvalSyntax.Sequence.counted
#print axioms JsProof.Test262.EvalSyntax.Sequence.addresses
#print axioms JsProof.Test262.EvalSyntax.Sequence.distinct
#print axioms JsProof.Test262.EvalSyntax.Sequence.checked
#print axioms JsProof.Test262.EvalSyntax.check
#print axioms JsProof.Test262.EvalSyntax.Observed
#print axioms JsProof.Test262.EvalSyntax.check_iff
#print axioms JsProof.Test262.EvalSyntax.lex
#print axioms JsProof.Test262.EvalSyntax.Read.indirect
#print axioms JsProof.Test262.EvalSyntax.Read.invoke
#print axioms JsProof.Test262.EvalSyntax.Read.loopHead
#print axioms JsProof.Test262.EvalSyntax.Read.caught
#print axioms JsProof.Test262.EvalSyntax.Read.ordinary
#print axioms JsProof.Test262.EvalSyntax.Read.named
#print axioms JsProof.Test262.EvalSyntax.Read.target
#print axioms JsProof.Test262.EvalSyntax.Read.helper
#print axioms JsProof.Test262.EvalSyntax.Read.task
#print axioms JsProof.Test262.EvalSyntax.Read.tasks
#print axioms JsProof.Test262.EvalSyntax.Read.script
#print axioms JsProof.Test262.EvalSyntax.parse
#print axioms JsProof.Test262.EvalSyntax.Pass
#print axioms JsProof.Test262.EvalSyntax.pass_both
#print axioms JsProof.Test262.EvalSyntax.replay
#print axioms JsProof.Test262.EvalSyntax.Pass.results
#print axioms JsProof.Test262.EvalSyntax.Tests.noOuterLoop
#print axioms JsProof.Test262.EvalSyntax.Tests.lineBeforeUpdate
#print axioms JsProof.Test262.EvalSyntax.Tests.validPostfix
#print axioms JsProof.Test262.EvalSyntax.Tests.updateWithOperand
#print axioms JsProof.Test262.EvalSyntax.Tests.callerFunction
#print axioms JsProof.Test262.EvalSyntax.Tests.incompleteOnly
#print axioms JsProof.Test262.EvalSyntax.Tests.missingBody
#print axioms JsProof.Test262.EvalSyntax.Tests.wrongConstructor
#print axioms JsProof.Test262.EvalSyntax.Tests.unsupportedInner
#print axioms JsProof.Test262.EvalSyntax.Tests.noFallback
#print axioms JsProof.Test262.EvalSyntax.Tests.noOuterTail
#print axioms JsProof.Test262.EvalSyntax.Tests.repeated
#print axioms JsProof.Test262.EvalSyntax.Tests.evaluatedTarget
#print axioms JsProof.Test262.EvalSyntax.Tests.callbackLoop
#print axioms JsProof.Test262.EvalSyntax.Tests.empty
