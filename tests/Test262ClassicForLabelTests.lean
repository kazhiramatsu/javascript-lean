import Test262ClassicForLabel
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForLabel.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def compare (s : String) := "if(__str!=='" ++ s ++ "'){throw new Test262Error('bad'+__str);}"

def pair (t result : String) :=
  "__str=''; outer:for(var index=0;index<2;index+=1){" ++
  "nested:for(var index_n=0;index_n<=index;index_n++){" ++
  "if(index*index_n==0)continue" ++ t ++ "; __str+=''+index+index_n;}}" ++ compare result

def triple (label mid : String) :=
  "var __str;" ++ pair label "11" ++ pair " outer" mid ++ pair "" "11"

theorem acceptedNested : accepted (triple " nested" "") = true := by kernel_rfl

theorem wrongTarget : accepted (triple " nested" "11") = false := by kernel_rfl

def short (gap : String) :=
  "var __str,index;__str=''" ++ gap ++
  "for(index=0;index<3;index+=1){if(index>1)break;__str+=index;}" ++ compare "01"

theorem inserted : accepted (short "\n") = true := by kernel_rfl
theorem badASI : accepted (short " ") = false := by kernel_rfl

theorem badLabel : accepted (triple "\nnested" "") = false := by kernel_rfl

theorem outOfScope : accepted (triple " away" "") = false := by kernel_rfl

theorem suffix : accepted (triple " nested" "" ++ "index++;") = false := by kernel_rfl

theorem carry_outer_stop :
    (perform .stop 1 3 (.pairs .outer) {}).2.i = 1 ∧
    (perform .stop 1 3 (.pairs .nested) {}).2.i = 3 := by
  exact ⟨rfl,rfl⟩

theorem transfer_skips_increment :
    (row .resume 0 .outer {i := 2}).2.j = 0 ∧
    (row .resume 0 .nested {i := 2}).2.j = 3 := by
  exact ⟨rfl,rfl⟩

end JsProof.Test262.ClassicForLabel.Tests

#print axioms JsProof.Test262.ClassicForLabel.Counter
#print axioms JsProof.Test262.ClassicForLabel.Counter.machine
#print axioms JsProof.Test262.ClassicForLabel.Falling
#print axioms JsProof.Test262.ClassicForLabel.Span
#print axioms JsProof.Test262.ClassicForLabel.scan
#print axioms JsProof.Test262.ClassicForLabel.Counter.run
#print axioms JsProof.Test262.ClassicForLabel.trace
#print axioms JsProof.Test262.ClassicForLabel.execution
#print axioms JsProof.Test262.ClassicForLabel.Exhausted
#print axioms JsProof.Test262.ClassicForLabel.Early
#print axioms JsProof.Test262.ClassicForLabel.fill_continue
#print axioms JsProof.Test262.ClassicForLabel.classification
#print axioms JsProof.Test262.ClassicForLabel.rank_limit
#print axioms JsProof.Test262.ClassicForLabel.sufficient
#print axioms JsProof.Test262.ClassicForLabel.Preserves
#print axioms JsProof.Test262.ClassicForLabel.Preserves.scan
#print axioms JsProof.Test262.ClassicForLabel.Preserves.run
#print axioms JsProof.Test262.ClassicForLabel.Transfer
#print axioms JsProof.Test262.ClassicForLabel.Target
#print axioms JsProof.Test262.ClassicForLabel.Target.name
#print axioms JsProof.Test262.ClassicForLabel.jump
#print axioms JsProof.Test262.ClassicForLabel.discharge
#print axioms JsProof.Test262.ClassicForLabel.local_resume
#print axioms JsProof.Test262.ClassicForLabel.outer_resume
#print axioms JsProof.Test262.ClassicForLabel.stopping
#print axioms JsProof.Test262.ClassicForLabel.State
#print axioms JsProof.Test262.ClassicForLabel.State.append
#print axioms JsProof.Test262.ClassicForLabel.State.reset
#print axioms JsProof.Test262.ClassicForLabel.State.outerNext
#print axioms JsProof.Test262.ClassicForLabel.State.innerNext
#print axioms JsProof.Test262.ClassicForLabel.digit
#print axioms JsProof.Test262.ClassicForLabel.takeSingle
#print axioms JsProof.Test262.ClassicForLabel.takePair
#print axioms JsProof.Test262.ClassicForLabel.singleStep
#print axioms JsProof.Test262.ClassicForLabel.pairStep
#print axioms JsProof.Test262.ClassicForLabel.inner
#print axioms JsProof.Test262.ClassicForLabel.deliver
#print axioms JsProof.Test262.ClassicForLabel.row
#print axioms JsProof.Test262.ClassicForLabel.falls
#print axioms JsProof.Test262.ClassicForLabel.entry_unchanged
#print axioms JsProof.Test262.ClassicForLabel.row_falling
#print axioms JsProof.Test262.ClassicForLabel.row_preserves
#print axioms JsProof.Test262.ClassicForLabel.row_execution
#print axioms JsProof.Test262.ClassicForLabel.Layout
#print axioms JsProof.Test262.ClassicForLabel.outer
#print axioms JsProof.Test262.ClassicForLabel.outer_preserves
#print axioms JsProof.Test262.ClassicForLabel.outer_falling
#print axioms JsProof.Test262.ClassicForLabel.report
#print axioms JsProof.Test262.ClassicForLabel.perform
#print axioms JsProof.Test262.ClassicForLabel.outer_execution
#print axioms JsProof.Test262.ClassicForLabel.extraTest
#print axioms JsProof.Test262.ClassicForLabel.proceeds
#print axioms JsProof.Test262.ClassicForLabel.leaves
#print axioms JsProof.Test262.ClassicForLabel.closed
#print axioms JsProof.Test262.ClassicForLabel.more
#print axioms JsProof.Test262.ClassicForLabel.same_inner
#print axioms JsProof.Test262.ClassicForLabel.same_row
#print axioms JsProof.Test262.ClassicForLabel.same_scan
#print axioms JsProof.Test262.ClassicForLabel.same_local
#print axioms JsProof.Test262.ClassicForLabel.Job
#print axioms JsProof.Test262.ClassicForLabel.Job.counter
#print axioms JsProof.Test262.ClassicForLabel.Job.perform
#print axioms JsProof.Test262.ClassicForLabel.Job.check
#print axioms JsProof.Test262.ClassicForLabel.Complete
#print axioms JsProof.Test262.ClassicForLabel.performed
#print axioms JsProof.Test262.ClassicForLabel.Job.check_iff
#print axioms JsProof.Test262.ClassicForLabel.Series
#print axioms JsProof.Test262.ClassicForLabel.execute
#print axioms JsProof.Test262.ClassicForLabel.execute_iff
#print axioms JsProof.Test262.ClassicForLabel.Program
#print axioms JsProof.Test262.ClassicForLabel.check
#print axioms JsProof.Test262.ClassicForLabel.Observed
#print axioms JsProof.Test262.ClassicForLabel.check_iff
#print axioms JsProof.Test262.ClassicForLabel.piece
#print axioms JsProof.Test262.ClassicForLabel.tokenize
#print axioms JsProof.Test262.ClassicForLabel.lex
#print axioms JsProof.Test262.ClassicForLabel.reset
#print axioms JsProof.Test262.ClassicForLabel.head
#print axioms JsProof.Test262.ClassicForLabel.outerHead
#print axioms JsProof.Test262.ClassicForLabel.innerHead
#print axioms JsProof.Test262.ClassicForLabel.transfer
#print axioms JsProof.Test262.ClassicForLabel.target
#print axioms JsProof.Test262.ClassicForLabel.post
#print axioms JsProof.Test262.ClassicForLabel.one
#print axioms JsProof.Test262.ClassicForLabel.two
#print axioms JsProof.Test262.ClassicForLabel.parse
#print axioms JsProof.Test262.ClassicForLabel.NestedSound
#print axioms JsProof.Test262.ClassicForLabel.nested_sound
#print axioms JsProof.Test262.ClassicForLabel.Pass
#print axioms JsProof.Test262.ClassicForLabel.pass_both
#print axioms JsProof.Test262.ClassicForLabel.replay
#print axioms JsProof.Test262.ClassicForLabel.Tests.acceptedNested
#print axioms JsProof.Test262.ClassicForLabel.Tests.wrongTarget
#print axioms JsProof.Test262.ClassicForLabel.Tests.inserted
#print axioms JsProof.Test262.ClassicForLabel.Tests.badASI
#print axioms JsProof.Test262.ClassicForLabel.Tests.badLabel
#print axioms JsProof.Test262.ClassicForLabel.Tests.outOfScope
#print axioms JsProof.Test262.ClassicForLabel.Tests.suffix
#print axioms JsProof.Test262.ClassicForLabel.Tests.carry_outer_stop
#print axioms JsProof.Test262.ClassicForLabel.Tests.transfer_skips_increment
