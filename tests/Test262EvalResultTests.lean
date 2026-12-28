import Test262EvalResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalResult.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => both p
    | none => false
  | .error _ => false

theorem mixed :
    accepts "var x=new String('bad JS'); assert.sameValue((0,eval)(x),x,'boxed'); if(eval('x')!==x){throw new Test262Error('x'+eval('x'));}" = true := by kernel_rfl

theorem catchTwo :
    accepts "try{eval('throw 2');throw new Test262Error(''+(eval('throw 2')));}catch(e){if(e!==2){throw new Test262Error(''+(e));}}" = true := by kernel_rfl

theorem withoutStrings :
    accepts "var x = new String('x = 4'); if(eval(x)!==x){throw new Test262Error(''+(eval(x)));}" =
      true := by kernel_rfl

theorem wrongIdentity :
    accepts "var x = new String('x = 4'); assert.sameValue((0,eval)(x),'x = 4');" =
      false := by kernel_rfl

theorem wrongThrow :
    accepts "try{eval('throw 2');throw new Test262Error(''+(eval('throw 2')));}catch(e){if(e!==1){throw new Test262Error(''+(e));}}" = false := by kernel_rfl

theorem catchNormal :
    accepts "try{eval('1');throw new Test262Error(''+(eval('1')));}catch(e){if(e!==1){throw new Test262Error(''+(e));}}" = false := by kernel_rfl

theorem partialProgram :
    accepts "assert.sameValue((0,eval)('1; 3'),1);" = false := by kernel_rfl

theorem strictVarLocal :
    accepts "if(eval('var x=9')!==undefined){throw new Test262Error(''+eval('var x=9'));} if(eval('x')!==9){throw new Test262Error(''+eval('x'));}" =
      false := by kernel_rfl

theorem directGuard :
    accepts "if(eval('var x=9')!==undefined){throw new Test262Error(''+eval('var x=9'));}" =
      true := by kernel_rfl

theorem indirectVarPublic :
    accepts "assert.sameValue((0,eval)('var x=7'),undefined); assert.sameValue((0,eval)('x'),7);" =
      true := by kernel_rfl

theorem outsideStrictDirective :
    accepts "assert.sameValue((0,eval)(\"'use strict'\"),'use strict');" = false := by kernel_rfl

theorem guardShortened :
    accepts "if(eval('x')!==1){throw new Test262Error(''+(eval('x')));" = false := by kernel_rfl

theorem extraCommands :
    accepts "assert.sameValue((0,eval)('1'),1); bad();" = false := by kernel_rfl

theorem afterEmpty :
    accepts "assert.sameValue((0,eval)('{}'),undefined); assert.sameValue((0,eval)('do ; while(false)'),undefined);" = true := by kernel_rfl

theorem sideEffects :
    accepts "var x; assert.sameValue((0,eval)('x=1'),1); assert.sameValue((0,eval)('++x'),2); assert.sameValue((0,eval)('x'),2);" = true := by kernel_rfl

theorem ignoredProbe :
    accepts "var x=1;" = false := by kernel_rfl

end JsProof.Test262.EvalResult.Tests

#print axioms JsProof.Test262.EvalResult.Site
#print axioms JsProof.Test262.EvalResult.Site.strictCaller
#print axioms JsProof.Test262.EvalResult.Site.strict
#print axioms JsProof.Test262.EvalResult.route
#print axioms JsProof.Test262.EvalResult.Decoded
#print axioms JsProof.Test262.EvalResult.Completion
#print axioms JsProof.Test262.EvalResult.transfer
#print axioms JsProof.Test262.EvalResult.asText
#print axioms JsProof.Test262.EvalResult.Engine
#print axioms JsProof.Test262.EvalResult.perform
#print axioms JsProof.Test262.EvalResult.Performs
#print axioms JsProof.Test262.EvalResult.perform_iff
#print axioms JsProof.Test262.EvalResult.disabled
#print axioms JsProof.Test262.EvalResult.retained
#print axioms JsProof.Test262.EvalResult.parsesInvalid
#print axioms JsProof.Test262.EvalResult.completed
#print axioms JsProof.Test262.EvalResult.deterministic
#print axioms JsProof.Test262.EvalResult.Control
#print axioms JsProof.Test262.EvalResult.Control.statement
#print axioms JsProof.Test262.EvalResult.Control.raw
#print axioms JsProof.Test262.EvalResult.Control.annotated
#print axioms JsProof.Test262.EvalResult.Control.events
#print axioms JsProof.Test262.EvalResult.flow
#print axioms JsProof.Test262.EvalResult.normalValue
#print axioms JsProof.Test262.EvalResult.projected
#print axioms JsProof.Test262.EvalResult.Slot
#print axioms JsProof.Test262.EvalResult.Slot.spelling
#print axioms JsProof.Test262.EvalResult.Code
#print axioms JsProof.Test262.EvalResult.Allocation
#print axioms JsProof.Test262.EvalResult.State
#print axioms JsProof.Test262.EvalResult.State.make
#print axioms JsProof.Test262.EvalResult.fresh
#print axioms JsProof.Test262.EvalResult.Slot.key
#print axioms JsProof.Test262.EvalResult.State.read
#print axioms JsProof.Test262.EvalResult.State.declare
#print axioms JsProof.Test262.EvalResult.State.assign
#print axioms JsProof.Test262.EvalResult.assign_exact
#print axioms JsProof.Test262.EvalResult.Inner.slot
#print axioms JsProof.Test262.EvalResult.Inner.control
#print axioms JsProof.Test262.EvalResult.Inner.variableExpr
#print axioms JsProof.Test262.EvalResult.Inner.read
#print axioms JsProof.Test262.EvalResult.Inner.decode
#print axioms JsProof.Test262.EvalResult.Inner.decoded
#print axioms JsProof.Test262.EvalResult.write
#print axioms JsProof.Test262.EvalResult.evaluate
#print axioms JsProof.Test262.EvalResult.engine
#print axioms JsProof.Test262.EvalResult.increment_exact
#print axioms JsProof.Test262.EvalResult.incremented
#print axioms JsProof.Test262.EvalResult.privateVar
#print axioms JsProof.Test262.EvalResult.freshVar
#print axioms JsProof.Test262.EvalResult.Atom
#print axioms JsProof.Test262.EvalResult.Atom.eval
#print axioms JsProof.Test262.EvalResult.Check
#print axioms JsProof.Test262.EvalResult.Check.direct
#print axioms JsProof.Test262.EvalResult.Check.reply
#print axioms JsProof.Test262.EvalResult.strictEqual
#print axioms JsProof.Test262.EvalResult.Check.agrees
#print axioms JsProof.Test262.EvalResult.Probe
#print axioms JsProof.Test262.EvalResult.Probe.strings
#print axioms JsProof.Test262.EvalResult.Probe.site
#print axioms JsProof.Test262.EvalResult.Observation
#print axioms JsProof.Test262.EvalResult.extract
#print axioms JsProof.Test262.EvalResult.extract_iff
#print axioms JsProof.Test262.EvalResult.probe
#print axioms JsProof.Test262.EvalResult.Probed
#print axioms JsProof.Test262.EvalResult.probe_iff
#print axioms JsProof.Test262.EvalResult.Probed.identity
#print axioms JsProof.Test262.EvalResult.Probed.indirect
#print axioms JsProof.Test262.EvalResult.Probed.nested
#print axioms JsProof.Test262.EvalResult.Operand
#print axioms JsProof.Test262.EvalResult.Operand.eval
#print axioms JsProof.Test262.EvalResult.Command
#print axioms JsProof.Test262.EvalResult.Command.strings
#print axioms JsProof.Test262.EvalResult.Command.count
#print axioms JsProof.Test262.EvalResult.count
#print axioms JsProof.Test262.EvalResult.prepare
#print axioms JsProof.Test262.EvalResult.put
#print axioms JsProof.Test262.EvalResult.execute
#print axioms JsProof.Test262.EvalResult.Sequence
#print axioms JsProof.Test262.EvalResult.sequence_iff
#print axioms JsProof.Test262.EvalResult.Sequence.counted
#print axioms JsProof.Test262.EvalResult.Sequence.effect
#print axioms JsProof.Test262.EvalResult.Program
#print axioms JsProof.Test262.EvalResult.Program.canCompile
#print axioms JsProof.Test262.EvalResult.Program.run
#print axioms JsProof.Test262.EvalResult.Observed
#print axioms JsProof.Test262.EvalResult.check
#print axioms JsProof.Test262.EvalResult.run_iff
#print axioms JsProof.Test262.EvalResult.check_iff
#print axioms JsProof.Test262.EvalResult.lex
#print axioms JsProof.Test262.EvalResult.Read.atom
#print axioms JsProof.Test262.EvalResult.Read.spelling
#print axioms JsProof.Test262.EvalResult.Read.operand
#print axioms JsProof.Test262.EvalResult.Read.declare
#print axioms JsProof.Test262.EvalResult.Read.assign
#print axioms JsProof.Test262.EvalResult.Read.direct
#print axioms JsProof.Test262.EvalResult.Read.indirect
#print axioms JsProof.Test262.EvalResult.Read.handler
#print axioms JsProof.Test262.EvalResult.Read.command
#print axioms JsProof.Test262.EvalResult.Read.endsInCheck
#print axioms JsProof.Test262.EvalResult.Read.commands
#print axioms JsProof.Test262.EvalResult.parse
#print axioms JsProof.Test262.EvalResult.parse_iff
#print axioms JsProof.Test262.EvalResult.both
#print axioms JsProof.Test262.EvalResult.both_iff
#print axioms JsProof.Test262.EvalResult.Pass
#print axioms JsProof.Test262.EvalResult.pass_both
#print axioms JsProof.Test262.EvalResult.replay
#print axioms JsProof.Test262.EvalResult.Pass.effects
#print axioms JsProof.Test262.EvalResult.closed_gate
#print axioms JsProof.Test262.EvalResult.Tests.mixed
#print axioms JsProof.Test262.EvalResult.Tests.catchTwo
#print axioms JsProof.Test262.EvalResult.Tests.withoutStrings
#print axioms JsProof.Test262.EvalResult.Tests.wrongIdentity
#print axioms JsProof.Test262.EvalResult.Tests.wrongThrow
#print axioms JsProof.Test262.EvalResult.Tests.catchNormal
#print axioms JsProof.Test262.EvalResult.Tests.partialProgram
#print axioms JsProof.Test262.EvalResult.Tests.strictVarLocal
#print axioms JsProof.Test262.EvalResult.Tests.directGuard
#print axioms JsProof.Test262.EvalResult.Tests.indirectVarPublic
#print axioms JsProof.Test262.EvalResult.Tests.outsideStrictDirective
#print axioms JsProof.Test262.EvalResult.Tests.guardShortened
#print axioms JsProof.Test262.EvalResult.Tests.extraCommands
#print axioms JsProof.Test262.EvalResult.Tests.afterEmpty
#print axioms JsProof.Test262.EvalResult.Tests.sideEffects
#print axioms JsProof.Test262.EvalResult.Tests.ignoredProbe
