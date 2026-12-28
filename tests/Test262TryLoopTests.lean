import Test262TryLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryLoop.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def assertLast := "if(c!==3){throw new Test262Error('bad');}"

def transfer (op : String) :=
  "var c=0;for(var i=0;i<3;i++){" ++
  "try{throw 'x';}catch(er1){c+=1;break;}finally{" ++ op ++ ";}c=9;}" ++ assertLast

theorem overrideExit : accepted (transfer "continue") = true := by kernel_rfl

theorem rejectSuppressed :
    accepted "try{throw new Test262Error('hidden');}catch(e){}" = false := by kernel_rfl

theorem kept : accepted (transfer "break") = false := by kernel_rfl

theorem noLoop : accepted "try{}finally{break;}" = false := by kernel_rfl

theorem noTry : accepted "var c=0;" = false := by kernel_rfl

theorem emptyCatch : accepted "try{}catch{}" = true := by kernel_rfl

theorem missingHandler : accepted "try{}" = false := by kernel_rfl

theorem replacement :
    accepted ("var c=0;try{try{throw 'x';}finally{c=3;throw 'y';}}" ++
      "catch(e){if(e!=='y') throw new Test262Error('replaced');}" ++ assertLast) = true := by
  kernel_rfl

theorem shadowed :
    accepted ("try{throw 'x';}catch(e){try{throw 'y';}catch(e){" ++
      "if(e!=='y') throw new Test262Error('y');}if(e!=='x') throw new Test262Error('x');}") =
      true := by kernel_rfl

theorem unsupported :
    accepted "try{throw 1;}catch(e){try{x++;}catch(err){}}" = false := by kernel_rfl

theorem noProgress :
    accepted "var i=0;while(i<1){try{}catch{}}" = false := by kernel_rfl

theorem strict :
    accepted "try{throw '1';}catch(e){if(e!==1)throw new Test262Error('x');}" = false := by
  kernel_rfl

end JsProof.Test262.TryLoop.Tests

#print axioms JsProof.Test262.TryLoop.Loop
#print axioms JsProof.Test262.TryLoop.Next
#print axioms JsProof.Test262.TryLoop.carry
#print axioms JsProof.Test262.TryLoop.discharge
#print axioms JsProof.Test262.TryLoop.Loop.condition
#print axioms JsProof.Test262.TryLoop.Loop.step
#print axioms JsProof.Test262.TryLoop.Step
#print axioms JsProof.Test262.TryLoop.step_iff
#print axioms JsProof.Test262.TryLoop.break_skips
#print axioms JsProof.Test262.TryLoop.continue_updates
#print axioms JsProof.Test262.TryLoop.throw_skips
#print axioms JsProof.Test262.TryLoop.Loop.run
#print axioms JsProof.Test262.TryLoop.Trace
#print axioms JsProof.Test262.TryLoop.Trace.exact
#print axioms JsProof.Test262.TryLoop.run_iff
#print axioms JsProof.Test262.TryLoop.Trace.deterministic
#print axioms JsProof.Test262.TryLoop.Slot
#print axioms JsProof.Test262.TryLoop.Parameter
#print axioms JsProof.Test262.TryLoop.Value
#print axioms JsProof.Test262.TryLoop.Scope
#print axioms JsProof.Test262.TryLoop.lookup
#print axioms JsProof.Test262.TryLoop.here
#print axioms JsProof.Test262.TryLoop.other
#print axioms JsProof.Test262.TryLoop.enter
#print axioms JsProof.Test262.TryLoop.shadow
#print axioms JsProof.Test262.TryLoop.Store
#print axioms JsProof.Test262.TryLoop.Store.put
#print axioms JsProof.Test262.TryLoop.Store.get
#print axioms JsProof.Test262.TryLoop.read_back
#print axioms JsProof.Test262.TryLoop.Ref
#print axioms JsProof.Test262.TryLoop.Ref.read
#print axioms JsProof.Test262.TryLoop.Op
#print axioms JsProof.Test262.TryLoop.Op.value
#print axioms JsProof.Test262.TryLoop.fits
#print axioms JsProof.Test262.TryLoop.Accurate
#print axioms JsProof.Test262.TryLoop.checked
#print axioms JsProof.Test262.TryLoop.operands
#print axioms JsProof.Test262.TryLoop.Store.integer
#print axioms JsProof.Test262.TryLoop.assign
#print axioms JsProof.Test262.TryLoop.assigned
#print axioms JsProof.Test262.TryLoop.update
#print axioms JsProof.Test262.TryLoop.Code
#print axioms JsProof.Test262.TryLoop.Operand
#print axioms JsProof.Test262.TryLoop.Operand.evaluate
#print axioms JsProof.Test262.TryLoop.Simple
#print axioms JsProof.Test262.TryLoop.simple
#print axioms JsProof.Test262.TryLoop.sequence
#print axioms JsProof.Test262.TryLoop.Comparison
#print axioms JsProof.Test262.TryLoop.compare
#print axioms JsProof.Test262.TryLoop.branch
#print axioms JsProof.Test262.TryLoop.Catch
#print axioms JsProof.Test262.TryLoop.handler
#print axioms JsProof.Test262.TryLoop.finallyCode
#print axioms JsProof.Test262.TryLoop.protect
#print axioms JsProof.Test262.TryLoop.loop
#print axioms JsProof.Test262.TryLoop.cycle
#print axioms JsProof.Test262.TryLoop.Stmt
#print axioms JsProof.Test262.TryLoop.compile
#print axioms JsProof.Test262.TryLoop.protect_iff
#print axioms JsProof.Test262.TryLoop.cycle_iff
#print axioms JsProof.Test262.TryLoop.skip_right
#print axioms JsProof.Test262.TryLoop.Safe
#print axioms JsProof.Test262.TryLoop.Monitored
#print axioms JsProof.Test262.TryLoop.assign_failed
#print axioms JsProof.Test262.TryLoop.update_failed
#print axioms JsProof.Test262.TryLoop.monitored_simple
#print axioms JsProof.Test262.TryLoop.monitored_sequence
#print axioms JsProof.Test262.TryLoop.monitored_branch
#print axioms JsProof.Test262.TryLoop.handle_failed
#print axioms JsProof.Test262.TryLoop.clean_failed
#print axioms JsProof.Test262.TryLoop.monitored_protect
#print axioms JsProof.Test262.TryLoop.lastStore
#print axioms JsProof.Test262.TryLoop.step_failed
#print axioms JsProof.Test262.TryLoop.trace_failed
#print axioms JsProof.Test262.TryLoop.monitored
#print axioms JsProof.Test262.TryLoop.Implements
#print axioms JsProof.Test262.TryLoop.implements
#print axioms JsProof.Test262.TryLoop.Implements.unique
#print axioms JsProof.Test262.TryLoop.Implements.reject_prior
#print axioms JsProof.Test262.TryLoop.Program
#print axioms JsProof.Test262.TryLoop.check
#print axioms JsProof.Test262.TryLoop.Observed
#print axioms JsProof.Test262.TryLoop.check_iff
#print axioms JsProof.Test262.TryLoop.piece
#print axioms JsProof.Test262.TryLoop.scan
#print axioms JsProof.Test262.TryLoop.lex
#print axioms JsProof.Test262.TryLoop.Reader
#print axioms JsProof.Test262.TryLoop.name
#print axioms JsProof.Test262.TryLoop.variableName
#print axioms JsProof.Test262.TryLoop.localParameter
#print axioms JsProof.Test262.TryLoop.slot
#print axioms JsProof.Test262.TryLoop.reference
#print axioms JsProof.Test262.TryLoop.integer
#print axioms JsProof.Test262.TryLoop.literal
#print axioms JsProof.Test262.TryLoop.unbound
#print axioms JsProof.Test262.TryLoop.failure
#print axioms JsProof.Test262.TryLoop.operand
#print axioms JsProof.Test262.TryLoop.throwing
#print axioms JsProof.Test262.TryLoop.relation
#print axioms JsProof.Test262.TryLoop.binding
#print axioms JsProof.Test262.TryLoop.variables
#print axioms JsProof.Test262.TryLoop.postfixInc
#print axioms JsProof.Test262.TryLoop.operator
#print axioms JsProof.Test262.TryLoop.mutation
#print axioms JsProof.Test262.TryLoop.ReadStmt
#print axioms JsProof.Test262.TryLoop.list
#print axioms JsProof.Test262.TryLoop.block
#print axioms JsProof.Test262.TryLoop.testIf
#print axioms JsProof.Test262.TryLoop.catcher
#print axioms JsProof.Test262.TryLoop.protectedBlock
#print axioms JsProof.Test262.TryLoop.less
#print axioms JsProof.Test262.TryLoop.whileHead
#print axioms JsProof.Test262.TryLoop.iteration
#print axioms JsProof.Test262.TryLoop.read
#print axioms JsProof.Test262.TryLoop.parse
#print axioms JsProof.Test262.TryLoop.Pass
#print axioms JsProof.Test262.TryLoop.pass_both
#print axioms JsProof.Test262.TryLoop.replay
#print axioms JsProof.Test262.TryLoop.Tests.overrideExit
#print axioms JsProof.Test262.TryLoop.Tests.rejectSuppressed
#print axioms JsProof.Test262.TryLoop.Tests.kept
#print axioms JsProof.Test262.TryLoop.Tests.noLoop
#print axioms JsProof.Test262.TryLoop.Tests.noTry
#print axioms JsProof.Test262.TryLoop.Tests.emptyCatch
#print axioms JsProof.Test262.TryLoop.Tests.missingHandler
#print axioms JsProof.Test262.TryLoop.Tests.replacement
#print axioms JsProof.Test262.TryLoop.Tests.shadowed
#print axioms JsProof.Test262.TryLoop.Tests.unsupported
#print axioms JsProof.Test262.TryLoop.Tests.noProgress
#print axioms JsProof.Test262.TryLoop.Tests.strict
