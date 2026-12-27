import Test262ForOfResult
import Test262Reflexivity

set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.ResultAccess.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match read ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false

def seed :=
  "var iterable={};var i,firstIterResult;iterable[Symbol.iterator]=function(){" ++
  "var finalIterResult={value:null,done:true};var nextIterResult=firstIterResult;" ++
  "return {next:function(){var iterResult=nextIterResult;nextIterResult=finalIterResult;" ++
  "return iterResult;}};};"

def trial (value count : String) :=
  "firstIterResult=" ++ value ++ ";i=0;for(var x of iterable){i++;}" ++
  "assert.sameValue(i," ++ count ++ ");"

theorem sample : accepted (seed ++ trial "{value:15,done:-0}" "1" ++
    trial "/regexp/" "1" ++ trial "{done:{}}" "0") = true := by kernel_rfl

theorem non_iterable : accepted ("var x;assert.throws(TypeError,function(){" ++
    "for(x of 92){} });") = true := by kernel_rfl

theorem flags : accepted (seed ++ trial "/regexp/g" "1") = false := by kernel_rfl

theorem division : accepted (seed ++ trial "n/regexp/" "1") = false := by kernel_rfl

theorem string_literal :
    accepted (seed ++ trial "'/regexp/'" "1") = false := by kernel_rfl

theorem no_checks : accepted seed = false := by kernel_rfl

theorem nan : accepted (seed ++ trial "{done:NaN}" "1") = true := by kernel_rfl

theorem symbol : accepted (seed ++ trial "{done:Symbol()}" "0") = true := by kernel_rfl

theorem truthy_string : accepted (seed ++ trial "{done:'0'}" "1") = false := by kernel_rfl

theorem false_empty : accepted (seed ++ trial "{done:''}" "0") = false := by kernel_rfl

theorem no_method : accepted ("var x;assert.throws(TypeError,function(){" ++
    "for(x of 'ok'){} });") = false := by kernel_rfl

theorem extra_call :
    accepted (seed ++ trial "{}" "1" ++ "iterable.next();") = false := by kernel_rfl

theorem primitive_not_done :
    accepted (seed ++ trial "true" "0") = false := by kernel_rfl

theorem object_accepted :
    accepted (seed ++ "firstIterResult={};assert.throws(TypeError,function(){" ++
      "for(var x of iterable){} });") = false := by kernel_rfl

theorem skipped_value :
    let p := Trial.mk (.own .shift) (.proxy true (.num 99) .custom)
      (.fail .custom) .noChecks
    (p.run .null).map (fun r => r.state.trace) =
      some [.fetchNext .direct,.callNext,.done .trap] := by rfl

theorem captured_in_loop :
    let p := Trial.mk (.getter (.conditional (.num 17))) final
      (.compare 17 (some .ordinary)) (.cache 1 1)
    (p.run .null).map (fun r => (r.state.loads,r.state.i,r.state.slot)) =
      some (1,1,.trap .ordinary) := by rfl

end JsProof.Test262.ForOf.ResultAccess.Tests

#print axioms JsProof.Test262.ForOf.ResultAccess.Primitive
#print axioms JsProof.Test262.ForOf.ResultAccess.Primitive.truth
#print axioms JsProof.Test262.ForOf.ResultAccess.Operand
#print axioms JsProof.Test262.ForOf.ResultAccess.Operand.truth
#print axioms JsProof.Test262.ForOf.ResultAccess.Slot
#print axioms JsProof.Test262.ForOf.ResultAccess.Access
#print axioms JsProof.Test262.ForOf.ResultAccess.Slot.get
#print axioms JsProof.Test262.ForOf.ResultAccess.Shape
#print axioms JsProof.Test262.ForOf.ResultAccess.Event
#print axioms JsProof.Test262.ForOf.ResultAccess.flag
#print axioms JsProof.Test262.ForOf.ResultAccess.final
#print axioms JsProof.Test262.ForOf.ResultAccess.project
#print axioms JsProof.Test262.ForOf.ResultAccess.extract
#print axioms JsProof.Test262.ForOf.ResultAccess.short_circuit
#print axioms JsProof.Test262.ForOf.ResultAccess.reads_value
#print axioms JsProof.Test262.ForOf.ResultAccess.proxy_true
#print axioms JsProof.Test262.ForOf.ResultAccess.proxy_false
#print axioms JsProof.Test262.ForOf.ResultAccess.primitive_error
#print axioms JsProof.Test262.ForOf.ResultAccess.ordinary_getter
#print axioms JsProof.Test262.ForOf.ResultAccess.inherited
#print axioms JsProof.Test262.ForOf.ResultAccess.Head
#print axioms JsProof.Test262.ForOf.ResultAccess.Base
#print axioms JsProof.Test262.ForOf.ResultAccess.Head.base
#print axioms JsProof.Test262.ForOf.ResultAccess.getIterator
#print axioms JsProof.Test262.ForOf.ResultAccess.pristine
#print axioms JsProof.Test262.ForOf.ResultAccess.no_lookup
#print axioms JsProof.Test262.ForOf.ResultAccess.Method
#print axioms JsProof.Test262.ForOf.ResultAccess.Property
#print axioms JsProof.Test262.ForOf.ResultAccess.Command
#print axioms JsProof.Test262.ForOf.ResultAccess.Expect
#print axioms JsProof.Test262.ForOf.ResultAccess.Trial
#print axioms JsProof.Test262.ForOf.ResultAccess.State
#print axioms JsProof.Test262.ForOf.ResultAccess.State.log
#print axioms JsProof.Test262.ForOf.ResultAccess.Trial.start
#print axioms JsProof.Test262.ForOf.ResultAccess.load
#print axioms JsProof.Test262.ForOf.ResultAccess.result
#print axioms JsProof.Test262.ForOf.ResultAccess.call
#print axioms JsProof.Test262.ForOf.ResultAccess.replace
#print axioms JsProof.Test262.ForOf.ResultAccess.State.bump
#print axioms JsProof.Test262.ForOf.ResultAccess.body
#print axioms JsProof.Test262.ForOf.ResultAccess.engine
#print axioms JsProof.Test262.ForOf.ResultAccess.captured
#print axioms JsProof.Test262.ForOf.ResultAccess.slot_ignored
#print axioms JsProof.Test262.ForOf.ResultAccess.conditional_done
#print axioms JsProof.Test262.ForOf.ResultAccess.ordinary_first
#print axioms JsProof.Test262.ForOf.ResultAccess.forwarding
#print axioms JsProof.Test262.ForOf.ResultAccess.Trial.run
#print axioms JsProof.Test262.ForOf.ResultAccess.valid
#print axioms JsProof.Test262.ForOf.ResultAccess.Task
#print axioms JsProof.Test262.ForOf.ResultAccess.Answer
#print axioms JsProof.Test262.ForOf.ResultAccess.Task.eval
#print axioms JsProof.Test262.ForOf.ResultAccess.Answer.carry
#print axioms JsProof.Test262.ForOf.ResultAccess.execute
#print axioms JsProof.Test262.ForOf.ResultAccess.Step
#print axioms JsProof.Test262.ForOf.ResultAccess.History
#print axioms JsProof.Test262.ForOf.ResultAccess.step_iff
#print axioms JsProof.Test262.ForOf.ResultAccess.history_iff
#print axioms JsProof.Test262.ForOf.ResultAccess.History.length
#print axioms JsProof.Test262.ForOf.ResultAccess.retrieval
#print axioms JsProof.Test262.ForOf.ResultAccess.cached_run
#print axioms JsProof.Test262.ForOf.ResultAccess.proxy_does_not_read_value
#print axioms JsProof.Test262.ForOf.ResultAccess.no_result_access
#print axioms JsProof.Test262.ForOf.ResultAccess.regexMarker
#print axioms JsProof.Test262.ForOf.ResultAccess.piece
#print axioms JsProof.Test262.ForOf.ResultAccess.scan
#print axioms JsProof.Test262.ForOf.ResultAccess.lex
#print axioms JsProof.Test262.ForOf.ResultAccess.primitive
#print axioms JsProof.Test262.ForOf.ResultAccess.operand
#print axioms JsProof.Test262.ForOf.ResultAccess.phrase
#print axioms JsProof.Test262.ForOf.ResultAccess.ret
#print axioms JsProof.Test262.ForOf.ResultAccess.trapIf
#print axioms JsProof.Test262.ForOf.ResultAccess.proxyShape
#print axioms JsProof.Test262.ForOf.ResultAccess.objectShape
#print axioms JsProof.Test262.ForOf.ResultAccess.shape
#print axioms JsProof.Test262.ForOf.ResultAccess.descriptor
#print axioms JsProof.Test262.ForOf.ResultAccess.defineGetter
#print axioms JsProof.Test262.ForOf.ResultAccess.declaration
#print axioms JsProof.Test262.ForOf.ResultAccess.iteratorMethod
#print axioms JsProof.Test262.ForOf.ResultAccess.expectError
#print axioms JsProof.Test262.ForOf.ResultAccess.resultLiteral
#print axioms JsProof.Test262.ForOf.ResultAccess.shifting
#print axioms JsProof.Test262.ForOf.ResultAccess.repeatedSetup
#print axioms JsProof.Test262.ForOf.ResultAccess.counted
#print axioms JsProof.Test262.ForOf.ResultAccess.noCounter
#print axioms JsProof.Test262.ForOf.ResultAccess.nextTrial
#print axioms JsProof.Test262.ForOf.ResultAccess.repeated
#print axioms JsProof.Test262.ForOf.ResultAccess.proxyIterator
#print axioms JsProof.Test262.ForOf.ResultAccess.defineNext
#print axioms JsProof.Test262.ForOf.ResultAccess.cache
#print axioms JsProof.Test262.ForOf.ResultAccess.invalidHead
#print axioms JsProof.Test262.ForOf.ResultAccess.headErrors
#print axioms JsProof.Test262.ForOf.ResultAccess.hasCheck
#print axioms JsProof.Test262.ForOf.ResultAccess.read
#print axioms JsProof.Test262.ForOf.ResultAccess.nonempty
#print axioms JsProof.Test262.ForOf.ResultAccess.check
#print axioms JsProof.Test262.ForOf.ResultAccess.Pass
#print axioms JsProof.Test262.ForOf.ResultAccess.pass_both
#print axioms JsProof.Test262.ForOf.ResultAccess.replay
#print axioms JsProof.Test262.ForOf.ResultAccess.exactly_one_load
#print axioms JsProof.Test262.ForOf.ResultAccess.valid_protocol_error
#print axioms JsProof.Test262.ForOf.ResultAccess.history_unique
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.sample
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.non_iterable
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.flags
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.division
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.string_literal
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.no_checks
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.nan
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.symbol
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.truthy_string
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.false_empty
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.no_method
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.extra_call
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.primitive_not_done
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.object_accepted
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.skipped_value
#print axioms JsProof.Test262.ForOf.ResultAccess.Tests.captured_in_loop
