import Test262ForOfRead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Tests

def accepts {α β : Type} (d : Profile α β) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match d.read ts with
    | some p => d.check p
    | none => false
  | .error _ => false

def exampleLoop (instruction count : String) :=
  "function* values(){ yield 8; yield 11; yield 15; }" ++
  "var iterator=values(); var i=0; for(var x of iterator){" ++
  "try { throw new Error(); } catch(err) {i++; " ++ instruction ++
  "; throw new Test262Error('inner'); } throw new Test262Error('outer'); }" ++
  "assert.sameValue(i," ++ count ++ ");"

theorem count_three : accepts abrupt (exampleLoop "continue" "3") = true := by kernel_rfl

theorem stopped_early : accepts abrupt (exampleLoop "break" "3") = false := by kernel_rfl

theorem break_early : accepts abrupt (exampleLoop "break" "1") = true := by kernel_rfl

theorem missing_label :
    accepts abrupt (exampleLoop "continue outer" "1") = false := by kernel_rfl

theorem no_function :
    accepts abrupt (exampleLoop "return 7" "3") = false := by kernel_rfl

theorem extra_statement :
    accepts abrupt ((exampleLoop "break" "1") ++ "i++;") = false := by kernel_rfl

theorem line_break :
    transfer (.labelled true) [⟨.word "continue",false⟩,⟨.word "outer",true⟩,
      ⟨.semi,false⟩] = none := by kernel_rfl

theorem no_head :
    accepts abrupt "for (var x of iterator) {break;} assert.sameValue(i,0);" = false :=
  by kernel_rfl

theorem body_effects :
    let body := Region.direct (.count (.stop none none) (.test none))
    let p : Loop := ⟨⟨[.num 13,.num 25],some .ordinary,false⟩,.direct,body,1⟩
    p.eval.map (fun r => (r.state.localState.events,r.state.generator.returns,
        r.state.generator.pull.1)) =
        some ([.assign (.num 13),.increment 0],1,.done) := by kernel_rfl

theorem natural_exhaustion :
    let body := Region.direct (.count (.next none none) (.test none))
    let p : Loop := ⟨⟨[.num 13,.num 25],none,false⟩,.direct,body,2⟩
    p.eval.map (fun r => (r.why,r.state.generator.returns,r.state.localState.i)) =
        some (.exhausted,0,2) := by kernel_rfl

theorem next_throws :
    let body := Region.direct (.count (.next none none) (.test none))
    let p : Loop := ⟨⟨[.num 13],some .ordinary,false⟩,.direct,body,1⟩
    p.eval.map (fun r => (r.why,r.state.generator.returns,r.exit)) =
        some (.protocol .ordinary,0,.raised .ordinary) := by kernel_rfl

def failClose : Cleanup Nat :=
  ⟨fun s => (.callable,s+2),fun t => (.thrown .typeError,t+3)⟩

theorem closing_fault :
    failClose.close (.stop none none) 7 = (.raised .typeError,12) := by kernel_rfl

theorem preserve_fault :
    failClose.close (.raised .ordinary) 7 = (.raised .ordinary,12) := by kernel_rfl


end JsProof.Test262.ForOf.Tests

#print axioms JsProof.Test262.ForOf.Scalar
#print axioms JsProof.Test262.ForOf.Text
#print axioms JsProof.Test262.ForOf.Fault
#print axioms JsProof.Test262.ForOf.Exit
#print axioms JsProof.Test262.ForOf.blank
#print axioms JsProof.Test262.ForOf.Exit.fill
#print axioms JsProof.Test262.ForOf.Exit.continues
#print axioms JsProof.Test262.ForOf.Exit.carried
#print axioms JsProof.Test262.ForOf.Exit.finish
#print axioms JsProof.Test262.ForOf.ReturnMethod
#print axioms JsProof.Test262.ForOf.ReturnResult
#print axioms JsProof.Test262.ForOf.Cleanup
#print axioms JsProof.Test262.ForOf.prefer
#print axioms JsProof.Test262.ForOf.resolve
#print axioms JsProof.Test262.ForOf.Cleanup.close
#print axioms JsProof.Test262.ForOf.absent
#print axioms JsProof.Test262.ForOf.accessor_error
#print axioms JsProof.Test262.ForOf.non_callable
#print axioms JsProof.Test262.ForOf.call_after_get
#print axioms JsProof.Test262.ForOf.pending_throw
#print axioms JsProof.Test262.ForOf.close_frame
#print axioms JsProof.Test262.ForOf.outer_continue
#print axioms JsProof.Test262.ForOf.Pull
#print axioms JsProof.Test262.ForOf.Cause
#print axioms JsProof.Test262.ForOf.Final
#print axioms JsProof.Test262.ForOf.Progress
#print axioms JsProof.Test262.ForOf.Engine
#print axioms JsProof.Test262.ForOf.Engine.after
#print axioms JsProof.Test262.ForOf.Engine.step
#print axioms JsProof.Test262.ForOf.pump
#print axioms JsProof.Test262.ForOf.Execution
#print axioms JsProof.Test262.ForOf.Execution.replay
#print axioms JsProof.Test262.ForOf.sound
#print axioms JsProof.Test262.ForOf.pump_iff
#print axioms JsProof.Test262.ForOf.stable
#print axioms JsProof.Test262.ForOf.Execution.unique
#print axioms JsProof.Test262.ForOf.Execution.exact
#print axioms JsProof.Test262.ForOf.Prefix
#print axioms JsProof.Test262.ForOf.Last
#print axioms JsProof.Test262.ForOf.no_close_done
#print axioms JsProof.Test262.ForOf.no_close_failure
#print axioms JsProof.Test262.ForOf.body_step
#print axioms JsProof.Test262.ForOf.continued
#print axioms JsProof.Test262.ForOf.closed
#print axioms JsProof.Test262.ForOf.last_iff
#print axioms JsProof.Test262.ForOf.Execution.effects
#print axioms JsProof.Test262.ForOf.execution_of_effects
#print axioms JsProof.Test262.ForOf.execution_iff
#print axioms JsProof.Test262.ForOf.Execution.suppression
#print axioms JsProof.Test262.ForOf.Source
#print axioms JsProof.Test262.ForOf.Stage
#print axioms JsProof.Test262.ForOf.Cursor
#print axioms JsProof.Test262.ForOf.Cursor.start
#print axioms JsProof.Test262.ForOf.Cursor.enter
#print axioms JsProof.Test262.ForOf.Cursor.endBody
#print axioms JsProof.Test262.ForOf.Cursor.pull
#print axioms JsProof.Test262.ForOf.Cursor.close
#print axioms JsProof.Test262.ForOf.close_suspended
#print axioms JsProof.Test262.ForOf.after_close
#print axioms JsProof.Test262.ForOf.interrupt
#print axioms JsProof.Test262.ForOf.Client
#print axioms JsProof.Test262.ForOf.Body
#print axioms JsProof.Test262.ForOf.generator
#print axioms JsProof.Test262.ForOf.stage_pull
#print axioms JsProof.Test262.ForOf.generated_step
#print axioms JsProof.Test262.ForOf.generator_closed
#print axioms JsProof.Test262.ForOf.decrease
#print axioms JsProof.Test262.ForOf.total
#print axioms JsProof.Test262.ForOf.run
#print axioms JsProof.Test262.ForOf.finishes
#print axioms JsProof.Test262.ForOf.run_iff
#print axioms JsProof.Test262.ForOf.Tokens
#print axioms JsProof.Test262.ForOf.Reader
#print axioms JsProof.Test262.ForOf.lexAll
#print axioms JsProof.Test262.ForOf.Profile
#print axioms JsProof.Test262.ForOf.Profile.check
#print axioms JsProof.Test262.ForOf.Pass
#print axioms JsProof.Test262.ForOf.verdict
#print axioms JsProof.Test262.ForOf.pass_both
#print axioms JsProof.Test262.ForOf.Pass.replay
#print axioms JsProof.Test262.ForOf.sameNat
#print axioms JsProof.Test262.ForOf.numeric
#print axioms JsProof.Test262.ForOf.CounterEvent
#print axioms JsProof.Test262.ForOf.Counters
#print axioms JsProof.Test262.ForOf.Counters.log
#print axioms JsProof.Test262.ForOf.Counters.put
#print axioms JsProof.Test262.ForOf.Counters.bump
#print axioms JsProof.Test262.ForOf.followed
#print axioms JsProof.Test262.ForOf.Act
#print axioms JsProof.Test262.ForOf.Act.run
#print axioms JsProof.Test262.ForOf.handler
#print axioms JsProof.Test262.ForOf.finallyExit
#print axioms JsProof.Test262.ForOf.onExit
#print axioms JsProof.Test262.ForOf.Region
#print axioms JsProof.Test262.ForOf.Region.eval
#print axioms JsProof.Test262.ForOf.Region.body
#print axioms JsProof.Test262.ForOf.increment_break
#print axioms JsProof.Test262.ForOf.handler_propagates
#print axioms JsProof.Test262.ForOf.finally_preserves
#print axioms JsProof.Test262.ForOf.finally_replaces
#print axioms JsProof.Test262.ForOf.carried_into_catch
#print axioms JsProof.Test262.ForOf.Scope
#print axioms JsProof.Test262.ForOf.Loop
#print axioms JsProof.Test262.ForOf.LoopResult
#print axioms JsProof.Test262.ForOf.Loop.eval
#print axioms JsProof.Test262.ForOf.returned
#print axioms JsProof.Test262.ForOf.custom
#print axioms JsProof.Test262.ForOf.leavesOuter
#print axioms JsProof.Test262.ForOf.Scope.satisfied
#print axioms JsProof.Test262.ForOf.Loop.valid
#print axioms JsProof.Test262.ForOf.Loop.observations
#print axioms JsProof.Test262.ForOf.Loop.execution
#print axioms JsProof.Test262.ForOf.Loop.observed_close
#print axioms JsProof.Test262.ForOf.next_outer
#print axioms JsProof.Test262.ForOf.next_inner
#print axioms JsProof.Test262.ForOf.smallNumber
#print axioms JsProof.Test262.ForOf.semi
#print axioms JsProof.Test262.ForOf.testError
#print axioms JsProof.Test262.ForOf.poison
#print axioms JsProof.Test262.ForOf.readSource
#print axioms JsProof.Test262.ForOf.valuesPrefix
#print axioms JsProof.Test262.ForOf.values
#print axioms JsProof.Test262.ForOf.produce
#print axioms JsProof.Test262.ForOf.initializeVar
#print axioms JsProof.Test262.ForOf.increment
#print axioms JsProof.Test262.ForOf.addOne
#print axioms JsProof.Test262.ForOf.assertion
#print axioms JsProof.Test262.ForOf.head
#print axioms JsProof.Test262.ForOf.Wrapper
#print axioms JsProof.Test262.ForOf.target
#print axioms JsProof.Test262.ForOf.transfer
#print axioms JsProof.Test262.ForOf.act
#print axioms JsProof.Test262.ForOf.chunk
#print axioms JsProof.Test262.ForOf.optionalChunk
#print axioms JsProof.Test262.ForOf.catchStart
#print axioms JsProof.Test262.ForOf.region
#print axioms JsProof.Test262.ForOf.prologue
#print axioms JsProof.Test262.ForOf.epilogue
#print axioms JsProof.Test262.ForOf.readLoop
#print axioms JsProof.Test262.ForOf.abrupt
#print axioms JsProof.Test262.ForOf.terminal
#print axioms JsProof.Test262.ForOf.completed
#print axioms JsProof.Test262.ForOf.checked
#print axioms JsProof.Test262.ForOf.Tests.count_three
#print axioms JsProof.Test262.ForOf.Tests.stopped_early
#print axioms JsProof.Test262.ForOf.Tests.break_early
#print axioms JsProof.Test262.ForOf.Tests.missing_label
#print axioms JsProof.Test262.ForOf.Tests.no_function
#print axioms JsProof.Test262.ForOf.Tests.extra_statement
#print axioms JsProof.Test262.ForOf.Tests.line_break
#print axioms JsProof.Test262.ForOf.Tests.no_head
#print axioms JsProof.Test262.ForOf.Tests.body_effects
#print axioms JsProof.Test262.ForOf.Tests.natural_exhaustion
#print axioms JsProof.Test262.ForOf.Tests.next_throws
#print axioms JsProof.Test262.ForOf.Tests.closing_fault
#print axioms JsProof.Test262.ForOf.Tests.preserve_fault
