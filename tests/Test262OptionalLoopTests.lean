import Test262OptionalLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.OptionalLoop.Tests
open GeneratorMeta (ascii key num)
open Objects.ForIn (run still)

def verify (src : String) : Bool :=
  match Optional.lex src with
  | .ok ts => (parse ts).any check
  | .error _ => false

def choices (expected : String) :=
  "const obj={inner:{a:1,b:2}};let str='';for(const key in obj?.inner)" ++
  "{str+=key;}assert.sameValue('" ++ expected ++ "',str);"

theorem right : verify (choices "ab") = true := by kernel_rfl

theorem reversed : verify (choices "ba") = false := by kernel_rfl

theorem reject_more : verify (choices "ab" ++ ";") = false := by kernel_rfl

theorem wrong_touched : check (.repeatFor [1,0,0,1,1]) = false := by kernel_rfl

theorem pretest : (once false (initial {})).map (fun t => t.extra.trace) =
    some [.access,.increment] := by kernel_rfl

theorem posttest : (once true (initial {})).map (fun t => t.extra.trace) =
    some [.increment] := by kernel_rfl

def failing : Objects.Calls Counters :=
  fun _ _ _ h => (.throwValue (num 4),increment h)

theorem exceptional :
    Optional.nested failing (initial {}) (.object 1) (key "a") index 1 =
      some (.throwValue (num 4),initial {count := 1}) := by kernel_rfl

def layers : GeneratorMeta.Store := ⟨[
    {prototype := some 1,properties := [
      (key "a",.accessor (some 2) none false true),
      (.symbol 0,.fresh (num 4)),(key "b",.fresh (num 2))]},
    {properties := [(key "a",.fresh (num 1)),(key "b",.fresh (num 3)),
                    (key "c",.accessor (some 2) none true true)]},{}],()⟩

theorem inherited :
    run still 8 layers (.mk (some 0) [] none) =
      some ([ascii "b",ascii "c"],layers) := by kernel_rfl

theorem not_done :
    run still 7 layers (Objects.ForIn.start 0) = none := by kernel_rfl

def looped : GeneratorMeta.Store := ⟨[{prototype := some 0}],()⟩

theorem unsupported :
    run still 6 looped (Objects.ForIn.start 0) = none := by kernel_rfl

theorem unreachable :
    run still 8 layers (Objects.ForIn.start 17) = none := by kernel_rfl

end JsProof.Test262.OptionalLoop.Tests

#print axioms JsProof.Objects.ForIn.strings
#print axioms JsProof.Objects.ForIn.strings_iff
#print axioms JsProof.Objects.ForIn.names
#print axioms JsProof.Objects.ForIn.names_iff
#print axioms JsProof.Objects.ForIn.Cursor
#print axioms JsProof.Objects.ForIn.start
#print axioms JsProof.Objects.ForIn.Cursor.keys
#print axioms JsProof.Objects.ForIn.Cursor.up
#print axioms JsProof.Objects.ForIn.Cursor.pending
#print axioms JsProof.Objects.ForIn.Cursor.mark
#print axioms JsProof.Objects.ForIn.Progress
#print axioms JsProof.Objects.ForIn.recorded
#print axioms JsProof.Objects.ForIn.recorded_iff
#print axioms JsProof.Objects.ForIn.choose
#print axioms JsProof.Objects.ForIn.step
#print axioms JsProof.Objects.ForIn.Step
#print axioms JsProof.Objects.ForIn.step_ready
#print axioms JsProof.Objects.ForIn.Step.run
#print axioms JsProof.Objects.ForIn.step_iff
#print axioms JsProof.Objects.ForIn.Step.deterministic
#print axioms JsProof.Objects.ForIn.snapshot
#print axioms JsProof.Objects.ForIn.Body
#print axioms JsProof.Objects.ForIn.still
#print axioms JsProof.Objects.ForIn.Walk
#print axioms JsProof.Objects.ForIn.Output
#print axioms JsProof.Objects.ForIn.run
#print axioms JsProof.Objects.ForIn.Walk.replay
#print axioms JsProof.Objects.ForIn.unpack
#print axioms JsProof.Objects.ForIn.sound
#print axioms JsProof.Objects.ForIn.run_iff
#print axioms JsProof.Objects.ForIn.Walk.deterministic
#print axioms JsProof.Objects.ForIn.Step.skip_monotone
#print axioms JsProof.Objects.ForIn.Step.fresh
#print axioms JsProof.Objects.ForIn.Walk.unseen
#print axioms JsProof.Objects.ForIn.Walk.once
#print axioms JsProof.Objects.ForIn.hidden_shadows
#print axioms JsProof.Objects.ForIn.Walk.unchanged
#print axioms JsProof.Objects.ForIn.Visible
#print axioms JsProof.Objects.ForIn.own_visible
#print axioms JsProof.Objects.ForIn.parent_visible
#print axioms JsProof.Objects.ForIn.Complete
#print axioms JsProof.Objects.ForIn.starting
#print axioms JsProof.Objects.ForIn.Complete.follow
#print axioms JsProof.Objects.ForIn.Complete.mark
#print axioms JsProof.Objects.ForIn.Complete.skip
#print axioms JsProof.Objects.ForIn.Complete.emit
#print axioms JsProof.Objects.ForIn.Complete.absent
#print axioms JsProof.Objects.ForIn.Outstanding
#print axioms JsProof.Objects.ForIn.Step.skip_outstanding
#print axioms JsProof.Objects.ForIn.Step.emit_outstanding
#print axioms JsProof.Objects.ForIn.Walk.outstanding
#print axioms JsProof.Objects.ForIn.Walk.exact
#print axioms JsProof.Objects.ForIn.enumeration
#print axioms JsProof.Objects.ForIn.bound
#print axioms JsProof.Objects.ForIn.allowance
#print axioms JsProof.Objects.ForIn.covered
#print axioms JsProof.Objects.ForIn.width
#print axioms JsProof.Objects.ForIn.capacity
#print axioms JsProof.Objects.ForIn.budget
#print axioms JsProof.Objects.ForIn.symbolWidth
#print axioms JsProof.Objects.ForIn.symbol_below
#print axioms JsProof.Objects.ForIn.ceiling
#print axioms JsProof.Objects.ForIn.unused
#print axioms JsProof.Objects.ForIn.absent
#print axioms JsProof.Objects.ForIn.to_null
#print axioms JsProof.Objects.ForIn.Ends
#print axioms JsProof.Objects.ForIn.Ends.skip
#print axioms JsProof.Objects.ForIn.Ends.emit
#print axioms JsProof.Objects.ForIn.stop
#print axioms JsProof.Objects.ForIn.From
#print axioms JsProof.Objects.ForIn.drain
#print axioms JsProof.Objects.ForIn.from_node
#print axioms JsProof.Objects.ForIn.depth
#print axioms JsProof.Objects.ForIn.total
#print axioms JsProof.Objects.ForIn.added
#print axioms JsProof.Objects.ForIn.Shield
#print axioms JsProof.Objects.ForIn.Shield.tail
#print axioms JsProof.Objects.ForIn.Shield.skip
#print axioms JsProof.Objects.ForIn.Shield.emit
#print axioms JsProof.Objects.ForIn.choose_put
#print axioms JsProof.Objects.ForIn.Shield.agree
#print axioms JsProof.Objects.ForIn.Walk.retain
#print axioms JsProof.Objects.ForIn.Walk.same_body
#print axioms JsProof.Objects.ForIn.first_shield
#print axioms JsProof.Objects.ForIn.insert_after_first
#print axioms JsProof.Test262.OptionalLoop.Event
#print axioms JsProof.Test262.OptionalLoop.Counters
#print axioms JsProof.Test262.OptionalLoop.Store
#print axioms JsProof.Test262.OptionalLoop.initial
#print axioms JsProof.Test262.OptionalLoop.record
#print axioms JsProof.Test262.OptionalLoop.increment
#print axioms JsProof.Test262.OptionalLoop.getter
#print axioms JsProof.Test262.OptionalLoop.index
#print axioms JsProof.Test262.OptionalLoop.nested
#print axioms JsProof.Test262.OptionalLoop.touched_skipped
#print axioms JsProof.Test262.OptionalLoop.Condition
#print axioms JsProof.Test262.OptionalLoop.inspect
#print axioms JsProof.Test262.OptionalLoop.Instruction
#print axioms JsProof.Test262.OptionalLoop.body
#print axioms JsProof.Test262.OptionalLoop.Update
#print axioms JsProof.Test262.OptionalLoop.update
#print axioms JsProof.Test262.OptionalLoop.Loop
#print axioms JsProof.Test262.OptionalLoop.loop
#print axioms JsProof.Test262.OptionalLoop.once
#print axioms JsProof.Test262.OptionalLoop.guardLoop
#print axioms JsProof.Test262.OptionalLoop.compareLoop
#print axioms JsProof.Test262.OptionalLoop.chain
#print axioms JsProof.Test262.OptionalLoop.do_while
#print axioms JsProof.Test262.OptionalLoop.while_do
#print axioms JsProof.Test262.OptionalLoop.nullish
#print axioms JsProof.Test262.OptionalLoop.no_second_update
#print axioms JsProof.Test262.OptionalLoop.one_getter
#print axioms JsProof.Test262.OptionalLoop.Batch
#print axioms JsProof.Test262.OptionalLoop.reset
#print axioms JsProof.Test262.OptionalLoop.sequence
#print axioms JsProof.Test262.OptionalLoop.accesses
#print axioms JsProof.Test262.OptionalLoop.sequence_result
#print axioms JsProof.Test262.OptionalLoop.realm
#print axioms JsProof.Test262.OptionalLoop.unreachable
#print axioms JsProof.Test262.OptionalLoop.missing
#print axioms JsProof.Test262.OptionalLoop.acquire
#print axioms JsProof.Test262.OptionalLoop.throws
#print axioms JsProof.Test262.OptionalLoop.fieldErrors
#print axioms JsProof.Test262.OptionalLoop.errors
#print axioms JsProof.Test262.OptionalLoop.all_errors
#print axioms JsProof.Test262.OptionalLoop.inner
#print axioms JsProof.Test262.OptionalLoop.listed
#print axioms JsProof.Test262.OptionalLoop.ordered
#print axioms JsProof.Test262.OptionalLoop.exact_keys
#print axioms JsProof.Test262.OptionalLoop.Program
#print axioms JsProof.Test262.OptionalLoop.Observation
#print axioms JsProof.Test262.OptionalLoop.evaluate
#print axioms JsProof.Test262.OptionalLoop.accept
#print axioms JsProof.Test262.OptionalLoop.observed
#print axioms JsProof.Test262.OptionalLoop.execution
#print axioms JsProof.Test262.OptionalLoop.Agrees
#print axioms JsProof.Test262.OptionalLoop.check
#print axioms JsProof.Test262.OptionalLoop.answer
#print axioms JsProof.Test262.OptionalLoop.check_iff
#print axioms JsProof.Test262.OptionalLoop.access
#print axioms JsProof.Test262.OptionalLoop.bump
#print axioms JsProof.Test262.OptionalLoop.countBody
#print axioms JsProof.Test262.OptionalLoop.objectA
#print axioms JsProof.Test262.OptionalLoop.whileBody
#print axioms JsProof.Test262.OptionalLoop.sameValue
#print axioms JsProof.Test262.OptionalLoop.single
#print axioms JsProof.Test262.OptionalLoop.propertyNames
#print axioms JsProof.Test262.OptionalLoop.failure
#print axioms JsProof.Test262.OptionalLoop.failures
#print axioms JsProof.Test262.OptionalLoop.comparison
#print axioms JsProof.Test262.OptionalLoop.untilPositive
#print axioms JsProof.Test262.OptionalLoop.startLoop
#print axioms JsProof.Test262.OptionalLoop.first
#print axioms JsProof.Test262.OptionalLoop.guarded
#print axioms JsProof.Test262.OptionalLoop.last
#print axioms JsProof.Test262.OptionalLoop.repeatFor
#print axioms JsProof.Test262.OptionalLoop.parse
#print axioms JsProof.Test262.OptionalLoop.Pass
#print axioms JsProof.Test262.OptionalLoop.pass_both
#print axioms JsProof.Test262.OptionalLoop.checked
#print axioms JsProof.Test262.OptionalLoop.replay
#print axioms JsProof.Test262.OptionalLoop.Tests.right
#print axioms JsProof.Test262.OptionalLoop.Tests.reversed
#print axioms JsProof.Test262.OptionalLoop.Tests.reject_more
#print axioms JsProof.Test262.OptionalLoop.Tests.wrong_touched
#print axioms JsProof.Test262.OptionalLoop.Tests.pretest
#print axioms JsProof.Test262.OptionalLoop.Tests.posttest
#print axioms JsProof.Test262.OptionalLoop.Tests.exceptional
#print axioms JsProof.Test262.OptionalLoop.Tests.inherited
#print axioms JsProof.Test262.OptionalLoop.Tests.not_done
#print axioms JsProof.Test262.OptionalLoop.Tests.unsupported
#print axioms JsProof.Test262.OptionalLoop.Tests.unreachable
