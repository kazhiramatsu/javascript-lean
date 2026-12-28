import Test262ClassicForUpdate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForUpdate.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def guardCode (name value : String) :=
  "if(" ++ name ++ "!==" ++ value ++ ")throw new Test262Error('failed'+" ++ name ++ ");"

def sample (start : String) :=
  "for(var i=0;i<2;i++){}" ++ guardCode "i" "2" ++
  "var j=0;for(var i=" ++ start ++ ";i>1;i=i/2){j++;}" ++ guardCode "i" "1" ++ guardCode "j" "2"

theorem exact : accepted (sample "4") = true := by kernel_rfl

theorem fractional : accepted (sample "5") = false := by kernel_rfl

theorem subtraction : Op.down.defined 0 = false := by kernel_rfl

theorem square_over : Op.square.defined (2^27) = false := by kernel_rfl

theorem limit : Op.square.defined (2^26) = true := by kernel_rfl

theorem overflow : Op.up.defined (2^53) = false := by kernel_rfl

def asyncExample (gap : String) :=
  "var i=0;var counter=0;for(async" ++ gap ++
  "of=>{};i<2;++i){++counter;}assert.sameValue(counter,2);"

theorem arrow : accepted (asyncExample " ") = true := by kernel_rfl

theorem arrowBreak : accepted (asyncExample "\n") = false := by kernel_rfl

theorem postfixLineBreak : accepted ("for(var i=0;i<1;i\n++){}" ++ guardCode "i" "1") =
    false := by kernel_rfl

theorem suffix : accepted (sample "4" ++ "j++;") = false := by kernel_rfl

theorem repeated :
    check ⟨.repeatedVar,⟨⟨.declaration,.flag,.declareAndAdd,.off⟩,.same 1⟩,[]⟩ = true :=
  by kernel_rfl

theorem wrongFinalValue :
    check ⟨.repeatedVar,⟨⟨.declaration,.flag,.declareAndAdd,.off⟩,.same 2⟩,[]⟩ = false :=
  by kernel_rfl


end JsProof.Test262.ClassicForUpdate.Tests

#print axioms JsProof.Test262.ClassicForUpdate.fits
#print axioms JsProof.Test262.ClassicForUpdate.Exact
#print axioms JsProof.Test262.ClassicForUpdate.accurate
#print axioms JsProof.Test262.ClassicForUpdate.Op
#print axioms JsProof.Test262.ClassicForUpdate.Op.right
#print axioms JsProof.Test262.ClassicForUpdate.Op.eval
#print axioms JsProof.Test262.ClassicForUpdate.Op.guard
#print axioms JsProof.Test262.ClassicForUpdate.Op.defined
#print axioms JsProof.Test262.ClassicForUpdate.Equation
#print axioms JsProof.Test262.ClassicForUpdate.equation
#print axioms JsProof.Test262.ClassicForUpdate.arithmetic
#print axioms JsProof.Test262.ClassicForUpdate.Relation
#print axioms JsProof.Test262.ClassicForUpdate.Relation.holds
#print axioms JsProof.Test262.ClassicForUpdate.Relation.test
#print axioms JsProof.Test262.ClassicForUpdate.relation
#print axioms JsProof.Test262.ClassicForUpdate.Event
#print axioms JsProof.Test262.ClassicForUpdate.Event.allowed
#print axioms JsProof.Test262.ClassicForUpdate.Sound
#print axioms JsProof.Test262.ClassicForUpdate.event_ok
#print axioms JsProof.Test262.ClassicForUpdate.history
#print axioms JsProof.Test262.ClassicForUpdate.Frame
#print axioms JsProof.Test262.ClassicForUpdate.Frame.mark
#print axioms JsProof.Test262.ClassicForUpdate.Frame.update
#print axioms JsProof.Test262.ClassicForUpdate.Frame.branch
#print axioms JsProof.Test262.ClassicForUpdate.Frame.count
#print axioms JsProof.Test262.ClassicForUpdate.Head
#print axioms JsProof.Test262.ClassicForUpdate.Head.enter
#print axioms JsProof.Test262.ClassicForUpdate.Test
#print axioms JsProof.Test262.ClassicForUpdate.Test.run
#print axioms JsProof.Test262.ClassicForUpdate.Body
#print axioms JsProof.Test262.ClassicForUpdate.Body.run
#print axioms JsProof.Test262.ClassicForUpdate.Update
#print axioms JsProof.Test262.ClassicForUpdate.Update.run
#print axioms JsProof.Test262.ClassicForUpdate.Cycle
#print axioms JsProof.Test262.ClassicForUpdate.Cycle.loop
#print axioms JsProof.Test262.ClassicForUpdate.break_now
#print axioms JsProof.Test262.ClassicForUpdate.repeated_var
#print axioms JsProof.Test262.ClassicForUpdate.allocate_only
#print axioms JsProof.Test262.ClassicForUpdate.num
#print axioms JsProof.Test262.ClassicForUpdate.Goal
#print axioms JsProof.Test262.ClassicForUpdate.Goal.test
#print axioms JsProof.Test262.ClassicForUpdate.Goal.Holds
#print axioms JsProof.Test262.ClassicForUpdate.goal_iff
#print axioms JsProof.Test262.ClassicForUpdate.Job
#print axioms JsProof.Test262.ClassicForUpdate.normal
#print axioms JsProof.Test262.ClassicForUpdate.normal_iff
#print axioms JsProof.Test262.ClassicForUpdate.accepted
#print axioms JsProof.Test262.ClassicForUpdate.Agreed
#print axioms JsProof.Test262.ClassicForUpdate.accepted_iff
#print axioms JsProof.Test262.ClassicForUpdate.budget
#print axioms JsProof.Test262.ClassicForUpdate.job
#print axioms JsProof.Test262.ClassicForUpdate.Finished
#print axioms JsProof.Test262.ClassicForUpdate.job_iff
#print axioms JsProof.Test262.ClassicForUpdate.Finished.exact
#print axioms JsProof.Test262.ClassicForUpdate.Series
#print axioms JsProof.Test262.ClassicForUpdate.run
#print axioms JsProof.Test262.ClassicForUpdate.run_iff
#print axioms JsProof.Test262.ClassicForUpdate.Series.exact
#print axioms JsProof.Test262.ClassicForUpdate.piece
#print axioms JsProof.Test262.ClassicForUpdate.tokenize
#print axioms JsProof.Test262.ClassicForUpdate.lex
#print axioms JsProof.Test262.ClassicForUpdate.Prelude
#print axioms JsProof.Test262.ClassicForUpdate.Program
#print axioms JsProof.Test262.ClassicForUpdate.comparison
#print axioms JsProof.Test262.ClassicForUpdate.update
#print axioms JsProof.Test262.ClassicForUpdate.verify
#print axioms JsProof.Test262.ClassicForUpdate.counted
#print axioms JsProof.Test262.ClassicForUpdate.later
#print axioms JsProof.Test262.ClassicForUpdate.numeric
#print axioms JsProof.Test262.ClassicForUpdate.doubleHead
#print axioms JsProof.Test262.ClassicForUpdate.doubled
#print axioms JsProof.Test262.ClassicForUpdate.hoist
#print axioms JsProof.Test262.ClassicForUpdate.arrow
#print axioms JsProof.Test262.ClassicForUpdate.duplicate
#print axioms JsProof.Test262.ClassicForUpdate.parse
#print axioms JsProof.Test262.ClassicForUpdate.Ready
#print axioms JsProof.Test262.ClassicForUpdate.ready
#print axioms JsProof.Test262.ClassicForUpdate.finalChecks
#print axioms JsProof.Test262.ClassicForUpdate.check
#print axioms JsProof.Test262.ClassicForUpdate.Observed
#print axioms JsProof.Test262.ClassicForUpdate.check_iff
#print axioms JsProof.Test262.ClassicForUpdate.Pass
#print axioms JsProof.Test262.ClassicForUpdate.pass_both
#print axioms JsProof.Test262.ClassicForUpdate.replay
#print axioms JsProof.Test262.ClassicForUpdate.Tests.exact
#print axioms JsProof.Test262.ClassicForUpdate.Tests.fractional
#print axioms JsProof.Test262.ClassicForUpdate.Tests.subtraction
#print axioms JsProof.Test262.ClassicForUpdate.Tests.square_over
#print axioms JsProof.Test262.ClassicForUpdate.Tests.limit
#print axioms JsProof.Test262.ClassicForUpdate.Tests.overflow
#print axioms JsProof.Test262.ClassicForUpdate.Tests.arrow
#print axioms JsProof.Test262.ClassicForUpdate.Tests.arrowBreak
#print axioms JsProof.Test262.ClassicForUpdate.Tests.postfixLineBreak
#print axioms JsProof.Test262.ClassicForUpdate.Tests.suffix
#print axioms JsProof.Test262.ClassicForUpdate.Tests.repeated
#print axioms JsProof.Test262.ClassicForUpdate.Tests.wrongFinalValue
