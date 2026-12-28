import Test262ClassicFor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicFor.Tests

def accepted (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def access (creating test : String) : String :=
  "var accessed=false;" ++ creating ++ "for(var i=0; " ++ test ++ ";)" ++
  "{accessed=true;break;} assert(accessed,'accessed !== true');"

def count (expr bump expected : String) : String :=
  "var count=0; for(var i=0; " ++ expr ++ ";) {" ++ bump ++
  ";} assert.sameValue(count," ++ expected ++ ",'count');"

def negative : String := "var numObj=new Number(-0);"

theorem signed_zero : accepted (count "-0" "count++" "0") = true := by kernel_rfl

theorem wrapper : accepted (access negative "numObj") = true := by kernel_rfl

theorem steady : accepted (count "1" "count++" "1") = false := by kernel_rfl
theorem misspelled : accepted (access negative "strObj") = false := by kernel_rfl

theorem initial_zero : accepted (access "" "-0") = false := by kernel_rfl

theorem late_update : accepted (count "false" "count\n++" "0") = false := by kernel_rfl

theorem wrongCtor : accepted (access "var numObj=new Boolean(-0);" "numObj") = false :=
  by kernel_rfl

theorem expected : accepted (count "NaN" "count++" "1") = false := by kernel_rfl

theorem trailing : accepted (access negative "numObj" ++ "numObj.valueOf();") = false :=
  by kernel_rfl

def events : Loop Nat where
  init n := (.ok (),n*10+1)
  copy n := (.ok (),n*10+2)
  test n := (.ok (.primitive (.flag true)),n*10+3)
  body n := (.next (some "same") (some (.num 7)),n*10+4)
  increment n := (.error .typeError,n*10+5)

theorem increment_error :
    run events ["same"] 1 0 = some ⟨.increment,.raised .typeError,123425⟩ := by kernel_rfl

theorem other_label :
    run events ["other"] 1 0 = some ⟨.body,.next (some "same") (some (.num 7)),1234⟩ :=
  by kernel_rfl

theorem no_test :
    run {events with copy := fun s => (.error .ordinary,s+9)} [] 0 0 =
      some ⟨.copy,.raised .ordinary,10⟩ := by kernel_rfl


end JsProof.Test262.ClassicFor.Tests

#print axioms JsProof.Test262.ClassicFor.Action
#print axioms JsProof.Test262.ClassicFor.Loop
#print axioms JsProof.Test262.ClassicFor.Phase
#print axioms JsProof.Test262.ClassicFor.Final
#print axioms JsProof.Test262.ClassicFor.Next
#print axioms JsProof.Test262.ClassicFor.skip
#print axioms JsProof.Test262.ClassicFor.always
#print axioms JsProof.Test262.ClassicFor.Final.statement
#print axioms JsProof.Test262.ClassicFor.Loop.clone
#print axioms JsProof.Test262.ClassicFor.Loop.enter
#print axioms JsProof.Test262.ClassicFor.Loop.advance
#print axioms JsProof.Test262.ClassicFor.Loop.after
#print axioms JsProof.Test262.ClassicFor.Loop.step
#print axioms JsProof.Test262.ClassicFor.execute
#print axioms JsProof.Test262.ClassicFor.run
#print axioms JsProof.Test262.ClassicFor.Begin
#print axioms JsProof.Test262.ClassicFor.begin_iff
#print axioms JsProof.Test262.ClassicFor.Tick
#print axioms JsProof.Test262.ClassicFor.Tick.evaluate
#print axioms JsProof.Test262.ClassicFor.tick_total
#print axioms JsProof.Test262.ClassicFor.tick_iff
#print axioms JsProof.Test262.ClassicFor.Trace
#print axioms JsProof.Test262.ClassicFor.Execution
#print axioms JsProof.Test262.ClassicFor.Trace.replay
#print axioms JsProof.Test262.ClassicFor.Trace.insufficient
#print axioms JsProof.Test262.ClassicFor.execute_iff
#print axioms JsProof.Test262.ClassicFor.run_iff
#print axioms JsProof.Test262.ClassicFor.Execution.exact
#print axioms JsProof.Test262.ClassicFor.Execution.deterministic
#print axioms JsProof.Test262.ClassicFor.Productive
#print axioms JsProof.Test262.ClassicFor.Productive.forever
#print axioms JsProof.Test262.ClassicFor.Productive.no_exit
#print axioms JsProof.Test262.ClassicFor.Countdown
#print axioms JsProof.Test262.ClassicFor.Countdown.trace
#print axioms JsProof.Test262.ClassicFor.Countdown.cost
#print axioms JsProof.Test262.ClassicFor.false_guard
#print axioms JsProof.Test262.ClassicFor.early
#print axioms JsProof.Test262.ClassicFor.Input
#print axioms JsProof.Test262.ClassicFor.Store
#print axioms JsProof.Test262.ClassicFor.prototypes
#print axioms JsProof.Test262.ClassicFor.proto
#print axioms JsProof.Test262.ClassicFor.point
#print axioms JsProof.Test262.ClassicFor.remember
#print axioms JsProof.Test262.ClassicFor.box
#print axioms JsProof.Test262.ClassicFor.create
#print axioms JsProof.Test262.ClassicFor.Input.condition
#print axioms JsProof.Test262.ClassicFor.Created
#print axioms JsProof.Test262.ClassicFor.create_iff
#print axioms JsProof.Test262.ClassicFor.Created.truth
#print axioms JsProof.Test262.ClassicFor.Created.privateSlot
#print axioms JsProof.Test262.ClassicFor.Block
#print axioms JsProof.Test262.ClassicFor.Program
#print axioms JsProof.Test262.ClassicFor.Frame
#print axioms JsProof.Test262.ClassicFor.before
#print axioms JsProof.Test262.ClassicFor.started
#print axioms JsProof.Test262.ClassicFor.successor
#print axioms JsProof.Test262.ClassicFor.midpoint
#print axioms JsProof.Test262.ClassicFor.assign
#print axioms JsProof.Test262.ClassicFor.bump
#print axioms JsProof.Test262.ClassicFor.machine
#print axioms JsProof.Test262.ClassicFor.quiet
#print axioms JsProof.Test262.ClassicFor.hit
#print axioms JsProof.Test262.ClassicFor.prepare
#print axioms JsProof.Test262.ClassicFor.skipped
#print axioms JsProof.Test262.ClassicFor.single
#print axioms JsProof.Test262.ClassicFor.always_bump
#print axioms JsProof.Test262.ClassicFor.no_limit
#print axioms JsProof.Test262.ClassicFor.exact_one
#print axioms JsProof.Test262.ClassicFor.assertion
#print axioms JsProof.Test262.ClassicFor.Returns
#print axioms JsProof.Test262.ClassicFor.returns_iff
#print axioms JsProof.Test262.ClassicFor.evaluate
#print axioms JsProof.Test262.ClassicFor.check
#print axioms JsProof.Test262.ClassicFor.Observed
#print axioms JsProof.Test262.ClassicFor.check_iff
#print axioms JsProof.Test262.ClassicFor.Post
#print axioms JsProof.Test262.ClassicFor.post
#print axioms JsProof.Test262.ClassicFor.literal
#print axioms JsProof.Test262.ClassicFor.boxNames
#print axioms JsProof.Test262.ClassicFor.declaration
#print axioms JsProof.Test262.ClassicFor.condition
#print axioms JsProof.Test262.ClassicFor.parse
#print axioms JsProof.Test262.ClassicFor.Pass
#print axioms JsProof.Test262.ClassicFor.pass_both
#print axioms JsProof.Test262.ClassicFor.replay
#print axioms JsProof.Test262.ClassicFor.checked
#print axioms JsProof.Test262.ClassicFor.Tests.signed_zero
#print axioms JsProof.Test262.ClassicFor.Tests.wrapper
#print axioms JsProof.Test262.ClassicFor.Tests.steady
#print axioms JsProof.Test262.ClassicFor.Tests.misspelled
#print axioms JsProof.Test262.ClassicFor.Tests.initial_zero
#print axioms JsProof.Test262.ClassicFor.Tests.late_update
#print axioms JsProof.Test262.ClassicFor.Tests.wrongCtor
#print axioms JsProof.Test262.ClassicFor.Tests.expected
#print axioms JsProof.Test262.ClassicFor.Tests.trailing
#print axioms JsProof.Test262.ClassicFor.Tests.increment_error
#print axioms JsProof.Test262.ClassicFor.Tests.other_label
#print axioms JsProof.Test262.ClassicFor.Tests.no_test
