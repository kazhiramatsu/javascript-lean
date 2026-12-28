import Test262JumpGroup
import Test262JumpGroupPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.JumpGroup.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def finishCount (n : String) := "assert.sameValue(count," ++ n ++ ",'final');"

def fail := "throw new Test262Error('unexpected');}"

def classic (ls target n : String) :=
  "var count=0,i;" ++ ls ++ "for(i=0;i<2;i++){count++;continue " ++ target ++
  ";" ++ fail ++ finishCount n

theorem second : accepted (classic "a:c:b:" "c" "2") = true := by kernel_rfl

def nested (ls inner expected : String) :=
  "var count=0,i;b:a:for(i=0;i<2;i++){" ++ ls ++ "for(var j=0;j<2;j++){" ++
  "count++;if(j==1)continue b;continue " ++ inner ++ ";" ++ fail ++ "}" ++ finishCount expected

theorem transfers : accepted (nested "d:c:" "c" "4") = true := by kernel_rfl

theorem duplicate : accepted (classic "a:b:a:" "a" "2") = false := by kernel_rfl

theorem wrong_target : accepted (classic "b:" "a" "2") = false := by kernel_rfl

theorem lost_break : accepted (classic "a:b:" "\nb" "2") = false := by kernel_rfl

theorem retarget : accepted (nested "c:d:" "a" "4") = false := by kernel_rfl

theorem collision : accepted (nested "a:c:" "c" "4") = false := by kernel_rfl

theorem wrong_count : accepted (nested "d:c:" "c" "2") = false := by kernel_rfl

def each (head n : String) :=
  "var count,i;count=0;a:b:for(var " ++ head ++ "){count++;continue b;" ++ fail ++ finishCount n

theorem keys_loop :
    accepted (each "key in {x:0,y:0,z:0}" "3") = true := by kernel_rfl

theorem values_loop :
    accepted (each "value of [0,0,0]" "3") = true := by kernel_rfl

theorem wrong_keys :
    accepted (each "key in {x:0,x:0,z:0}" "3") = false := by kernel_rfl

theorem extra :
    accepted (each "value of [0,0,0]" "3" ++ "throw 0;") = false := by kernel_rfl

theorem missing_body :
    accepted "var count,i;count=0;a:b:for(var key in {x:0,y:0,z:0})" = false := by kernel_rfl

end JsProof.Test262.JumpGroup.Tests

#print axioms JsProof.Test262.JumpGroup.wrap
#print axioms JsProof.Test262.JumpGroup.finish
#print axioms JsProof.Test262.JumpGroup.wrapped_iff
#print axioms JsProof.Test262.JumpGroup.normal
#print axioms JsProof.Test262.JumpGroup.pass_continue
#print axioms JsProof.Test262.JumpGroup.close_break
#print axioms JsProof.Test262.JumpGroup.across
#print axioms JsProof.Test262.JumpGroup.Atom
#print axioms JsProof.Test262.JumpGroup.State
#print axioms JsProof.Test262.JumpGroup.Act
#print axioms JsProof.Test262.JumpGroup.Exit
#print axioms JsProof.Test262.JumpGroup.Out
#print axioms JsProof.Test262.JumpGroup.Item
#print axioms JsProof.Test262.JumpGroup.Name
#print axioms JsProof.Test262.JumpGroup.read
#print axioms JsProof.Test262.JumpGroup.write
#print axioms JsProof.Test262.JumpGroup.successor
#print axioms JsProof.Test262.JumpGroup.successor_iff
#print axioms JsProof.Test262.JumpGroup.increment_exact
#print axioms JsProof.Test262.JumpGroup.comparisons
#print axioms JsProof.Test262.JumpGroup.sequence
#print axioms JsProof.Test262.JumpGroup.bump
#print axioms JsProof.Test262.JumpGroup.bumpI
#print axioms JsProof.Test262.JumpGroup.count
#print axioms JsProof.Test262.JumpGroup.resume
#print axioms JsProof.Test262.JumpGroup.stop
#print axioms JsProof.Test262.JumpGroup.poison
#print axioms JsProof.Test262.JumpGroup.branch
#print axioms JsProof.Test262.JumpGroup.increment
#print axioms JsProof.Test262.JumpGroup.skips_follower
#print axioms JsProof.Test262.JumpGroup.continues
#print axioms JsProof.Test262.JumpGroup.Form
#print axioms JsProof.Test262.JumpGroup.Form.first
#print axioms JsProof.Test262.JumpGroup.test
#print axioms JsProof.Test262.JumpGroup.repeatWith
#print axioms JsProof.Test262.JumpGroup.forever
#print axioms JsProof.Test262.JumpGroup.drive
#print axioms JsProof.Test262.JumpGroup.enters
#print axioms JsProof.Test262.JumpGroup.drive_iff
#print axioms JsProof.Test262.JumpGroup.Inner
#print axioms JsProof.Test262.JumpGroup.Inner.body
#print axioms JsProof.Test262.JumpGroup.Inner.model
#print axioms JsProof.Test262.JumpGroup.Inner.fuel
#print axioms JsProof.Test262.JumpGroup.Inner.init
#print axioms JsProof.Test262.JumpGroup.Inner.action
#print axioms JsProof.Test262.JumpGroup.nested_iff
#print axioms JsProof.Test262.JumpGroup.Numeric
#print axioms JsProof.Test262.JumpGroup.Numeric.form
#print axioms JsProof.Test262.JumpGroup.Numeric.body
#print axioms JsProof.Test262.JumpGroup.Numeric.model
#print axioms JsProof.Test262.JumpGroup.Numeric.fuel
#print axioms JsProof.Test262.JumpGroup.Numeric.action
#print axioms JsProof.Test262.JumpGroup.numeric_iff
#print axioms JsProof.Test262.JumpGroup.atIndex
#print axioms JsProof.Test262.JumpGroup.count_result
#print axioms JsProof.Test262.JumpGroup.before_count
#print axioms JsProof.Test262.JumpGroup.test_at
#print axioms JsProof.Test262.JumpGroup.numeric
#print axioms JsProof.Test262.JumpGroup.single_step
#print axioms JsProof.Test262.JumpGroup.repeat_trace
#print axioms JsProof.Test262.JumpGroup.exact_count
#print axioms JsProof.Test262.JumpGroup.do_once
#print axioms JsProof.Test262.JumpGroup.inPair
#print axioms JsProof.Test262.JumpGroup.enters_pair
#print axioms JsProof.Test262.JumpGroup.count_writes
#print axioms JsProof.Test262.JumpGroup.paired
#print axioms JsProof.Test262.JumpGroup.keys
#print axioms JsProof.Test262.JumpGroup.heap
#print axioms JsProof.Test262.JumpGroup.enumeration
#print axioms JsProof.Test262.JumpGroup.byKey
#print axioms JsProof.Test262.JumpGroup.keyLoop
#print axioms JsProof.Test262.JumpGroup.Visited
#print axioms JsProof.Test262.JumpGroup.keys_iff
#print axioms JsProof.Test262.JumpGroup.all_keys
#print axioms JsProof.Test262.JumpGroup.Use
#print axioms JsProof.Test262.JumpGroup.drain
#print axioms JsProof.Test262.JumpGroup.Drain
#print axioms JsProof.Test262.JumpGroup.drain_iff
#print axioms JsProof.Test262.JumpGroup.triple
#print axioms JsProof.Test262.JumpGroup.byValue
#print axioms JsProof.Test262.JumpGroup.valueLoop
#print axioms JsProof.Test262.JumpGroup.Drained
#print axioms JsProof.Test262.JumpGroup.values_iff
#print axioms JsProof.Test262.JumpGroup.all_values
#print axioms JsProof.Test262.JumpGroup.Job
#print axioms JsProof.Test262.JumpGroup.action
#print axioms JsProof.Test262.JumpGroup.Executed
#print axioms JsProof.Test262.JumpGroup.execution_iff
#print axioms JsProof.Test262.JumpGroup.Assertion
#print axioms JsProof.Test262.JumpGroup.Assertion.test
#print axioms JsProof.Test262.JumpGroup.Assertion.Holds
#print axioms JsProof.Test262.JumpGroup.Assertion.valid
#print axioms JsProof.Test262.JumpGroup.Command
#print axioms JsProof.Test262.JumpGroup.also
#print axioms JsProof.Test262.JumpGroup.Also
#print axioms JsProof.Test262.JumpGroup.also_iff
#print axioms JsProof.Test262.JumpGroup.Program
#print axioms JsProof.Test262.JumpGroup.verify
#print axioms JsProof.Test262.JumpGroup.Reports
#print axioms JsProof.Test262.JumpGroup.verify_iff
#print axioms JsProof.Test262.JumpGroup.check
#print axioms JsProof.Test262.JumpGroup.Observed
#print axioms JsProof.Test262.JumpGroup.check_iff
#print axioms JsProof.Test262.JumpGroup.lex
#print axioms JsProof.Test262.JumpGroup.known
#print axioms JsProof.Test262.JumpGroup.prefixes
#print axioms JsProof.Test262.JumpGroup.labels
#print axioms JsProof.Test262.JumpGroup.jump
#print axioms JsProof.Test262.JumpGroup.errorTail
#print axioms JsProof.Test262.JumpGroup.incrementStmt
#print axioms JsProof.Test262.JumpGroup.common
#print axioms JsProof.Test262.JumpGroup.guardAt
#print axioms JsProof.Test262.JumpGroup.limit
#print axioms JsProof.Test262.JumpGroup.header
#print axioms JsProof.Test262.JumpGroup.subloop
#print axioms JsProof.Test262.JumpGroup.forLoop
#print axioms JsProof.Test262.JumpGroup.whileHeader
#print axioms JsProof.Test262.JumpGroup.whileLoop
#print axioms JsProof.Test262.JumpGroup.assertion
#print axioms JsProof.Test262.JumpGroup.command
#print axioms JsProof.Test262.JumpGroup.reset
#print axioms JsProof.Test262.JumpGroup.commands
#print axioms JsProof.Test262.JumpGroup.parse
#print axioms JsProof.Test262.JumpGroup.Pass
#print axioms JsProof.Test262.JumpGroup.pass_both
#print axioms JsProof.Test262.JumpGroup.replay
#print axioms JsProof.Test262.JumpGroup.Tests.second
#print axioms JsProof.Test262.JumpGroup.Tests.transfers
#print axioms JsProof.Test262.JumpGroup.Tests.duplicate
#print axioms JsProof.Test262.JumpGroup.Tests.wrong_target
#print axioms JsProof.Test262.JumpGroup.Tests.lost_break
#print axioms JsProof.Test262.JumpGroup.Tests.retarget
#print axioms JsProof.Test262.JumpGroup.Tests.collision
#print axioms JsProof.Test262.JumpGroup.Tests.wrong_count
#print axioms JsProof.Test262.JumpGroup.Tests.keys_loop
#print axioms JsProof.Test262.JumpGroup.Tests.values_loop
#print axioms JsProof.Test262.JumpGroup.Tests.wrong_keys
#print axioms JsProof.Test262.JumpGroup.Tests.extra
#print axioms JsProof.Test262.JumpGroup.Tests.missing_body
