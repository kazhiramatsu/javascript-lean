import Test262LexicalFor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LexicalFor.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def exercise (left right : String) :=
  "let a=[];for(let i=0;i<3;" ++ left ++ ",++i){}" ++
  "for(let j=0;j<3;++j){assert.sameValue(" ++ right ++ ",a[j]());}"

def saveA := "a.push(function(){return i})"

theorem after_update : accepted (exercise saveA "j+1") = true := by kernel_rfl
theorem old_value_fails : accepted (exercise saveA "j") = false := by kernel_rfl
theorem return_breaks : accepted (exercise "a.push(function(){return/*\n*/i})" "j+1") = false := by kernel_rfl
theorem wrong_index : accepted (exercise saveA "k+1") = false := by kernel_rfl
theorem trailing : accepted (exercise saveA "j+1" ++ "void 0;") = false := by kernel_rfl

def run (producer check : String) :=
  "let a=[];for(let i=0" ++ producer ++
  "for(let k=0;k<2;++k){assert.sameValue(" ++ check ++ ",a[k]());}"

theorem retained : accepted (run ",f=function(){return i};i<2;++i){a.push(f);}" "0") =
    true := by kernel_rfl
theorem wrong_initial : accepted (run ",f=function(){return i};i<2;++i){a.push(f);}" "k") =
    false := by kernel_rfl
theorem final_guard : accepted (run ";a.push(function(){return i;}),i<2;++i){}" "k") =
    true := by kernel_rfl
theorem guard_always : answers (series .guard 0 7) = [expected 1 7] := by kernel_rfl

def lanes (right : String) :=
  "let a=[],b=[];for(let i=0,j=3;i<2;++i,++j){" ++
  "a.push(function(){return i;});b.push(function(){return j;});}" ++
  "for(let k=0;k<2;++k){assert.sameValue(k,a[k]());" ++ right ++ "}"

theorem independent : accepted (lanes "assert.sameValue(k+3,b[k]());") = true := by kernel_rfl
theorem mixed : accepted (lanes "assert.sameValue(k,b[k]());") = false := by kernel_rfl
theorem missing : accepted (lanes "") = false := by kernel_rfl

theorem failed_after_one : visits ⟨.body,4,.literal 0,none⟩ 1 = true ∧
    pass ⟨.body,4,.literal 0,none⟩ 1 = false := by
  constructor <;> kernel_rfl

end JsProof.Test262.LexicalFor.Tests

#print axioms JsProof.Test262.LexicalFor.Phase
#print axioms JsProof.Test262.LexicalFor.origin
#print axioms JsProof.Test262.LexicalFor.advance
#print axioms JsProof.Test262.LexicalFor.next
#print axioms JsProof.Test262.LexicalFor.terminal
#print axioms JsProof.Test262.LexicalFor.advance_steps
#print axioms JsProof.Test262.LexicalFor.position
#print axioms JsProof.Test262.LexicalFor.retained
#print axioms JsProof.Test262.LexicalFor.current
#print axioms JsProof.Test262.LexicalFor.carried
#print axioms JsProof.Test262.LexicalFor.write_capture
#print axioms JsProof.Test262.LexicalFor.update_sees_write
#print axioms JsProof.Test262.LexicalFor.Ref
#print axioms JsProof.Test262.LexicalFor.capture
#print axioms JsProof.Test262.LexicalFor.captured_address
#print axioms JsProof.Test262.LexicalFor.Observation
#print axioms JsProof.Test262.LexicalFor.invoke
#print axioms JsProof.Test262.LexicalFor.expected
#print axioms JsProof.Test262.LexicalFor.select
#print axioms JsProof.Test262.LexicalFor.snapshots
#print axioms JsProof.Test262.LexicalFor.size
#print axioms JsProof.Test262.LexicalFor.count
#print axioms JsProof.Test262.LexicalFor.valueAt
#print axioms JsProof.Test262.LexicalFor.siteAt
#print axioms JsProof.Test262.LexicalFor.response
#print axioms JsProof.Test262.LexicalFor.forecast
#print axioms JsProof.Test262.LexicalFor.invocation
#print axioms JsProof.Test262.LexicalFor.Aligned
#print axioms JsProof.Test262.LexicalFor.starts
#print axioms JsProof.Test262.LexicalFor.Aligned.step
#print axioms JsProof.Test262.LexicalFor.seen_before
#print axioms JsProof.Test262.LexicalFor.seen_after
#print axioms JsProof.Test262.LexicalFor.observations
#print axioms JsProof.Test262.LexicalFor.Local
#print axioms JsProof.Test262.LexicalFor.initial
#print axioms JsProof.Test262.LexicalFor.copy
#print axioms JsProof.Test262.LexicalFor.push
#print axioms JsProof.Test262.LexicalFor.condition
#print axioms JsProof.Test262.LexicalFor.statement
#print axioms JsProof.Test262.LexicalFor.increment
#print axioms JsProof.Test262.LexicalFor.move
#print axioms JsProof.Test262.LexicalFor.result
#print axioms JsProof.Test262.LexicalFor.current_move
#print axioms JsProof.Test262.LexicalFor.saved_move
#print axioms JsProof.Test262.LexicalFor.seed_move
#print axioms JsProof.Test262.LexicalFor.done
#print axioms JsProof.Test262.LexicalFor.first
#print axioms JsProof.Test262.LexicalFor.State
#print axioms JsProof.Test262.LexicalFor.State.transform
#print axioms JsProof.Test262.LexicalFor.start
#print axioms JsProof.Test262.LexicalFor.advanceState
#print axioms JsProof.Test262.LexicalFor.finalState
#print axioms JsProof.Test262.LexicalFor.final_zero
#print axioms JsProof.Test262.LexicalFor.final_succ
#print axioms JsProof.Test262.LexicalFor.flag
#print axioms JsProof.Test262.LexicalFor.pushed
#print axioms JsProof.Test262.LexicalFor.loop
#print axioms JsProof.Test262.LexicalFor.savedSlot
#print axioms JsProof.Test262.LexicalFor.step
#print axioms JsProof.Test262.LexicalFor.stopped
#print axioms JsProof.Test262.LexicalFor.trace
#print axioms JsProof.Test262.LexicalFor.series
#print axioms JsProof.Test262.LexicalFor.final
#print axioms JsProof.Test262.LexicalFor.execution
#print axioms JsProof.Test262.LexicalFor.answers
#print axioms JsProof.Test262.LexicalFor.history
#print axioms JsProof.Test262.LexicalFor.length
#print axioms JsProof.Test262.LexicalFor.pick
#print axioms JsProof.Test262.LexicalFor.present
#print axioms JsProof.Test262.LexicalFor.identity
#print axioms JsProof.Test262.LexicalFor.reference
#print axioms JsProof.Test262.LexicalFor.separate
#print axioms JsProof.Test262.LexicalFor.local_eq
#print axioms JsProof.Test262.LexicalFor.slots
#print axioms JsProof.Test262.LexicalFor.array
#print axioms JsProof.Test262.LexicalFor.literal
#print axioms JsProof.Test262.LexicalFor.slot
#print axioms JsProof.Test262.LexicalFor.indexed
#print axioms JsProof.Test262.LexicalFor.inserted
#print axioms JsProof.Test262.LexicalFor.Expect
#print axioms JsProof.Test262.LexicalFor.Expect.value
#print axioms JsProof.Test262.LexicalFor.added
#print axioms JsProof.Test262.LexicalFor.compared
#print axioms JsProof.Test262.LexicalFor.Program
#print axioms JsProof.Test262.LexicalFor.Program.other
#print axioms JsProof.Test262.LexicalFor.Program.primary
#print axioms JsProof.Test262.LexicalFor.Program.secondary
#print axioms JsProof.Test262.LexicalFor.valid
#print axioms JsProof.Test262.LexicalFor.accepts
#print axioms JsProof.Test262.LexicalFor.accepts_iff
#print axioms JsProof.Test262.LexicalFor.verify
#print axioms JsProof.Test262.LexicalFor.Probe
#print axioms JsProof.Test262.LexicalFor.verify_iff
#print axioms JsProof.Test262.LexicalFor.pass
#print axioms JsProof.Test262.LexicalFor.Checked
#print axioms JsProof.Test262.LexicalFor.pass_iff
#print axioms JsProof.Test262.LexicalFor.forecast_at
#print axioms JsProof.Test262.LexicalFor.read_map
#print axioms JsProof.Test262.LexicalFor.function_at
#print axioms JsProof.Test262.LexicalFor.within
#print axioms JsProof.Test262.LexicalFor.formula
#print axioms JsProof.Test262.LexicalFor.cursor
#print axioms JsProof.Test262.LexicalFor.cursor_index
#print axioms JsProof.Test262.LexicalFor.consumer
#print axioms JsProof.Test262.LexicalFor.finished
#print axioms JsProof.Test262.LexicalFor.failure
#print axioms JsProof.Test262.LexicalFor.visits
#print axioms JsProof.Test262.LexicalFor.all_before
#print axioms JsProof.Test262.LexicalFor.first_error
#print axioms JsProof.Test262.LexicalFor.entering
#print axioms JsProof.Test262.LexicalFor.advance_ok
#print axioms JsProof.Test262.LexicalFor.reach
#print axioms JsProof.Test262.LexicalFor.completed
#print axioms JsProof.Test262.LexicalFor.interrupted
#print axioms JsProof.Test262.LexicalFor.visits_iff
#print axioms JsProof.Test262.LexicalFor.check
#print axioms JsProof.Test262.LexicalFor.Stored
#print axioms JsProof.Test262.LexicalFor.stored
#print axioms JsProof.Test262.LexicalFor.Observed
#print axioms JsProof.Test262.LexicalFor.check_iff
#print axioms JsProof.Test262.LexicalFor.refuted
#print axioms JsProof.Test262.LexicalFor.lex
#print axioms JsProof.Test262.LexicalFor.closure
#print axioms JsProof.Test262.LexicalFor.save
#print axioms JsProof.Test262.LexicalFor.init
#print axioms JsProof.Test262.LexicalFor.comma
#print axioms JsProof.Test262.LexicalFor.statements
#print axioms JsProof.Test262.LexicalFor.producer
#print axioms JsProof.Test262.LexicalFor.expectedTerm
#print axioms JsProof.Test262.LexicalFor.assertion
#print axioms JsProof.Test262.LexicalFor.parse
#print axioms JsProof.Test262.LexicalFor.Pass
#print axioms JsProof.Test262.LexicalFor.pass_both
#print axioms JsProof.Test262.LexicalFor.replay
#print axioms JsProof.Test262.LexicalFor.Tests.after_update
#print axioms JsProof.Test262.LexicalFor.Tests.old_value_fails
#print axioms JsProof.Test262.LexicalFor.Tests.return_breaks
#print axioms JsProof.Test262.LexicalFor.Tests.wrong_index
#print axioms JsProof.Test262.LexicalFor.Tests.trailing
#print axioms JsProof.Test262.LexicalFor.Tests.retained
#print axioms JsProof.Test262.LexicalFor.Tests.wrong_initial
#print axioms JsProof.Test262.LexicalFor.Tests.final_guard
#print axioms JsProof.Test262.LexicalFor.Tests.guard_always
#print axioms JsProof.Test262.LexicalFor.Tests.independent
#print axioms JsProof.Test262.LexicalFor.Tests.mixed
#print axioms JsProof.Test262.LexicalFor.Tests.missing
#print axioms JsProof.Test262.LexicalFor.Tests.failed_after_one
