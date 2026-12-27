import Test262AsyncActivation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncActivation.Tests


def accepts (profile : Profile) (strict : Bool) (src : String) : Bool := Id.run do
  let .ok ts := lexAll src | return false
  let some p := parse ts | return false
  return check profile strict p

def edits (head body : String) : String :=
  "async " ++ head ++ " {arguments[0]=9;assert.sameValue(a," ++ body ++
  ");a=8;assert.sameValue(arguments[0],9);}foo(5).then($DONE,$DONE);"

theorem independent : accepts .reaction true (edits "function foo(a=11)" "5") = true :=
  by kernel_rfl

theorem unmapped_sloppy : accepts .reaction false (edits "function foo(a=11)" "9") = false :=
  by kernel_rfl

theorem rejected_first :
    let w : Writes := ⟨none,9,8,4,4,8⟩
    let r := w.invoke false
    r.second = none ∧ r.finalFrame.slot = some (num 9) ∧
      (Program.client false (.arguments w)).exit =
        ⟨[false],[[.testError 0]]⟩ :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem rejected_second :
    let w : Writes := ⟨none,9,9,4,8,8⟩
    let r := w.invoke false
    r.second = some false ∧ r.finalFrame.slot = some (num 4) ∧
      (Program.client false (.arguments w)).exit =
        ⟨[true,false],[[.testError 1]]⟩ :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem mapped :
    check .mapped false (.arguments ⟨none,9,9,8,8,5⟩) = true := by kernel_rfl

theorem invalid_mode :
    check .mapped true (.arguments ⟨none,9,5,8,9,5⟩) = false := by kernel_rfl

theorem line_break :
    accepts .reaction true (edits "/*\n*/function foo(a=11)" "5") = false := by kernel_rfl

theorem larger_payload :
    accepts .reaction true (edits "function foo(a=1001)" "5") = false := by kernel_rfl

theorem outside_fragment :
    accepts .reaction true (edits "function foo(a=11)" "5" ++ "foo();") = false := by kernel_rfl

theorem callback_shape :
    (Program.client true .receives).exit.reports = [[undef]] ∧
    (Program.client false .direct).exit.reports = [[]] ∧
    (Program.client false .expectRejection).exit.reports = [[]] :=
  ⟨rfl,rfl,rfl⟩

theorem no_catch :
    (driver orphan).check 400 = false := by kernel_rfl

theorem alternative_resolution : (Client.rejection false).exit.reports = [[message]] := rfl

theorem no_fuel :
    (driver (Program.client false .expectRejection)).check 0 = false := by kernel_rfl

theorem helper_wrong_mode : check .helper true .direct = false := by kernel_rfl

theorem helper_not_direct : check .reaction false .direct = false := by kernel_rfl

theorem declaration_promise : checkBoth .immediate (.fresh true) = true := by kernel_rfl


end JsProof.Test262.AsyncActivation.Tests

#print axioms JsProof.Test262.AsyncActivation.V
#print axioms JsProof.Test262.AsyncActivation.num
#print axioms JsProof.Test262.AsyncActivation.Frame
#print axioms JsProof.Test262.AsyncActivation.linked
#print axioms JsProof.Test262.AsyncActivation.enter
#print axioms JsProof.Test262.AsyncActivation.Frame.writeIndex
#print axioms JsProof.Test262.AsyncActivation.Frame.writeParameter
#print axioms JsProof.Test262.AsyncActivation.Frame.slot
#print axioms JsProof.Test262.AsyncActivation.Frame.Bound
#print axioms JsProof.Test262.AsyncActivation.initial
#print axioms JsProof.Test262.AsyncActivation.after_index
#print axioms JsProof.Test262.AsyncActivation.after_parameter
#print axioms JsProof.Test262.AsyncActivation.Frame.Bound.read
#print axioms JsProof.Test262.AsyncActivation.aliases
#print axioms JsProof.Test262.AsyncActivation.Receiver
#print axioms JsProof.Test262.AsyncActivation.bindThis
#print axioms JsProof.Test262.AsyncActivation.direct
#print axioms JsProof.Test262.AsyncActivation.via_call
#print axioms JsProof.Test262.AsyncActivation.realm
#print axioms JsProof.Test262.AsyncActivation.promiseInstance
#print axioms JsProof.Test262.AsyncActivation.fresh_instance
#print axioms JsProof.Test262.AsyncActivation.Writes
#print axioms JsProof.Test262.AsyncActivation.Step
#print axioms JsProof.Test262.AsyncActivation.Result
#print axioms JsProof.Test262.AsyncActivation.Writes.invoke
#print axioms JsProof.Test262.AsyncActivation.Writes.mapped
#print axioms JsProof.Test262.AsyncActivation.Writes.readParameter
#print axioms JsProof.Test262.AsyncActivation.Writes.readIndex
#print axioms JsProof.Test262.AsyncActivation.Writes.prefix
#print axioms JsProof.Test262.AsyncActivation.Writes.both_iff
#print axioms JsProof.Test262.AsyncActivation.Profile
#print axioms JsProof.Test262.AsyncActivation.Program
#print axioms JsProof.Test262.AsyncActivation.Program.profile
#print axioms JsProof.Test262.AsyncActivation.Profile.admits
#print axioms JsProof.Test262.AsyncActivation.NonCallable
#print axioms JsProof.Test262.AsyncActivation.operand
#print axioms JsProof.Test262.AsyncActivation.primitiveFailure
#print axioms JsProof.Test262.AsyncActivation.non_callable
#print axioms JsProof.Test262.AsyncActivation.Client
#print axioms JsProof.Test262.AsyncActivation.Program.client
#print axioms JsProof.Test262.AsyncActivation.Task
#print axioms JsProof.Test262.AsyncActivation.State
#print axioms JsProof.Test262.AsyncActivation.Job
#print axioms JsProof.Test262.AsyncActivation.Batch
#print axioms JsProof.Test262.AsyncActivation.Driver
#print axioms JsProof.Test262.AsyncActivation.World
#print axioms JsProof.Test262.AsyncActivation.undef
#print axioms JsProof.Test262.AsyncActivation.typeError
#print axioms JsProof.Test262.AsyncActivation.message
#print axioms JsProof.Test262.AsyncActivation.normal
#print axioms JsProof.Test262.AsyncActivation.assertionFailed
#print axioms JsProof.Test262.AsyncActivation.throwOrFallthrough
#print axioms JsProof.Test262.AsyncActivation.Client.returned
#print axioms JsProof.Test262.AsyncActivation.Client.probes
#print axioms JsProof.Test262.AsyncActivation.Client.handler
#print axioms JsProof.Test262.AsyncActivation.Client.subscription
#print axioms JsProof.Test262.AsyncActivation.start
#print axioms JsProof.Test262.AsyncActivation.callback
#print axioms JsProof.Test262.AsyncActivation.handle
#print axioms JsProof.Test262.AsyncActivation.Client.goal
#print axioms JsProof.Test262.AsyncActivation.driver
#print axioms JsProof.Test262.AsyncActivation.Client.jobs
#print axioms JsProof.Test262.AsyncActivation.Client.exit
#print axioms JsProof.Test262.AsyncActivation.Client.unhandled
#print axioms JsProof.Test262.AsyncActivation.Client.Valid
#print axioms JsProof.Test262.AsyncActivation.Complete
#print axioms JsProof.Test262.AsyncActivation.complete
#print axioms JsProof.Test262.AsyncActivation.Complete.budget
#print axioms JsProof.Test262.AsyncActivation.Complete.valid
#print axioms JsProof.Test262.AsyncActivation.passes_iff
#print axioms JsProof.Test262.AsyncActivation.check_iff
#print axioms JsProof.Test262.AsyncActivation.argument_passes
#print axioms JsProof.Test262.AsyncActivation.receiver_passes
#print axioms JsProof.Test262.AsyncActivation.rejection_observed
#print axioms JsProof.Test262.AsyncActivation.orphan
#print axioms JsProof.Test262.AsyncActivation.observed_but_unhandled
#print axioms JsProof.Test262.AsyncActivation.Operation
#print axioms JsProof.Test262.AsyncActivation.Site
#print axioms JsProof.Test262.AsyncActivation.Snapshot
#print axioms JsProof.Test262.AsyncActivation.failCall
#print axioms JsProof.Test262.AsyncActivation.evaluate
#print axioms JsProof.Test262.AsyncActivation.parameter_fails
#print axioms JsProof.Test262.AsyncActivation.operand_fails
#print axioms JsProof.Test262.AsyncActivation.no_await
#print axioms JsProof.Test262.AsyncActivation.reportFault
#print axioms JsProof.Test262.AsyncActivation.from_body
#print axioms JsProof.Test262.AsyncActivation.lexAll
#print axioms JsProof.Test262.AsyncActivation.Tokens
#print axioms JsProof.Test262.AsyncActivation.functionHead
#print axioms JsProof.Test262.AsyncActivation.done
#print axioms JsProof.Test262.AsyncActivation.emptyCall
#print axioms JsProof.Test262.AsyncActivation.anonymous
#print axioms JsProof.Test262.AsyncActivation.named
#print axioms JsProof.Test262.AsyncActivation.rejection
#print axioms JsProof.Test262.AsyncActivation.same
#print axioms JsProof.Test262.AsyncActivation.globalCall
#print axioms JsProof.Test262.AsyncActivation.explicitCall
#print axioms JsProof.Test262.AsyncActivation.small
#print axioms JsProof.Test262.AsyncActivation.initializer
#print axioms JsProof.Test262.AsyncActivation.indexZero
#print axioms JsProof.Test262.AsyncActivation.writes
#print axioms JsProof.Test262.AsyncActivation.parse
#print axioms JsProof.Test262.AsyncActivation.parseFault
#print axioms JsProof.Test262.AsyncActivation.check
#print axioms JsProof.Test262.AsyncActivation.checkBoth
#print axioms JsProof.Test262.AsyncActivation.Verified
#print axioms JsProof.Test262.AsyncActivation.verified_iff
#print axioms JsProof.Test262.AsyncActivation.Pass
#print axioms JsProof.Test262.AsyncActivation.pass
#print axioms JsProof.Test262.AsyncActivation.both
#print axioms JsProof.Test262.AsyncActivation.Pass.replay
#print axioms JsProof.Test262.AsyncActivation.Verified.writes
#print axioms JsProof.Test262.AsyncActivation.Verified.before_body
#print axioms JsProof.Test262.AsyncActivation.Pass.execution
#print axioms JsProof.Test262.AsyncActivation.Diagnostic
#print axioms JsProof.Test262.AsyncActivation.diagnostic
#print axioms JsProof.Test262.AsyncActivation.Tests.independent
#print axioms JsProof.Test262.AsyncActivation.Tests.unmapped_sloppy
#print axioms JsProof.Test262.AsyncActivation.Tests.rejected_first
#print axioms JsProof.Test262.AsyncActivation.Tests.rejected_second
#print axioms JsProof.Test262.AsyncActivation.Tests.mapped
#print axioms JsProof.Test262.AsyncActivation.Tests.invalid_mode
#print axioms JsProof.Test262.AsyncActivation.Tests.line_break
#print axioms JsProof.Test262.AsyncActivation.Tests.larger_payload
#print axioms JsProof.Test262.AsyncActivation.Tests.outside_fragment
#print axioms JsProof.Test262.AsyncActivation.Tests.callback_shape
#print axioms JsProof.Test262.AsyncActivation.Tests.no_catch
#print axioms JsProof.Test262.AsyncActivation.Tests.alternative_resolution
#print axioms JsProof.Test262.AsyncActivation.Tests.no_fuel
#print axioms JsProof.Test262.AsyncActivation.Tests.helper_wrong_mode
#print axioms JsProof.Test262.AsyncActivation.Tests.helper_not_direct
#print axioms JsProof.Test262.AsyncActivation.Tests.declaration_promise
