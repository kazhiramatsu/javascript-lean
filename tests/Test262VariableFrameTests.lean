import Test262VariableFrame
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.VariableFrame.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def errorBranch := "{throw new Test262Error('changed');}"

def eager (left right op : String) :=
  "try{__x=__x;__y=__x?'yes':'no';__z=__z===__x?4:5;}catch(e)" ++ errorBranch ++
  "assert.throws(ReferenceError,function(){__something__undefined=__something__undefined;});" ++
  "if((__y!=='" ++ left ++ "')&(__z!==" ++ right ++ "))" ++ errorBranch ++
  "var __x,__y=true,__z=__y?'a':'b';if(!__y" ++ op ++ "!(__z='last'))" ++ errorBranch

def outer (k : String) := "if(__var!=='" ++ k ++ "')" ++ errorBranch
def layer (binders finalValue : String) :=
  "(function(){" ++ binders ++ "__var='i';(function(){__var='j'})();" ++
  "(function(){var __var='k'})();" ++ outer "j" ++ "})();" ++ outer finalValue
def shared := "var __var='start';" ++ layer "var " "start" ++ layer "" "j"

theorem right_mismatch_only : accepted (eager "no" "7" "&") = true := by kernel_rfl
theorem shared_updates : accepted shared = true := by kernel_rfl

def branch (b gap : String) :=
  "var THERE='other';var HERE='yes';if(__func!==undefined)" ++ errorBranch ++
  "if(" ++ b ++ "){var __func=function(){return" ++ gap ++ "HERE;};}" ++
  "else{var __func=function(){return THERE;};};if(__func()!==HERE)" ++ errorBranch

theorem selects_then : accepted (branch "true" " ") = true := by kernel_rfl
theorem selects_wrong : accepted (branch "false" " ") = false := by kernel_rfl
theorem asi_return : accepted (branch "true" "\n") = false := by kernel_rfl
theorem weak_guard : accepted (eager "other" "4" "&") = true := by kernel_rfl
theorem both_wrong : accepted (eager "other" "7" "&") = false := by kernel_rfl
theorem logical_different : accepted (eager "no" "4" "&&") = false := by kernel_rfl
theorem trailing_assignment : accepted (shared ++ "__var='s';") = false := by kernel_rfl

theorem no_local_change :
    accepted ("var __var='start';" ++ layer "var " "j" ++ layer "" "j") = false :=
  by kernel_rfl

end JsProof.Test262.VariableFrame.Tests

#print axioms JsProof.Test262.VariableFrame.Chain
#print axioms JsProof.Test262.VariableFrame.V
#print axioms JsProof.Test262.VariableFrame.mutable
#print axioms JsProof.Test262.VariableFrame.enter
#print axioms JsProof.Test262.VariableFrame.update
#print axioms JsProof.Test262.VariableFrame.nested
#print axioms JsProof.Test262.VariableFrame.fresh
#print axioms JsProof.Test262.VariableFrame.outward
#print axioms JsProof.Test262.VariableFrame.level
#print axioms JsProof.Test262.VariableFrame.local_level
#print axioms JsProof.Test262.VariableFrame.captured_level
#print axioms JsProof.Test262.VariableFrame.Round
#print axioms JsProof.Test262.VariableFrame.Pair
#print axioms JsProof.Test262.VariableFrame.stringValue
#print axioms JsProof.Test262.VariableFrame.runLevel
#print axioms JsProof.Test262.VariableFrame.observeLevels
#print axioms JsProof.Test262.VariableFrame.level_trace
#print axioms JsProof.Test262.VariableFrame.lookup
#print axioms JsProof.Test262.VariableFrame.slot
#print axioms JsProof.Test262.VariableFrame.x
#print axioms JsProof.Test262.VariableFrame.y
#print axioms JsProof.Test262.VariableFrame.z
#print axioms JsProof.Test262.VariableFrame.other
#print axioms JsProof.Test262.VariableFrame.declared
#print axioms JsProof.Test262.VariableFrame.conditional
#print axioms JsProof.Test262.VariableFrame.Choices
#print axioms JsProof.Test262.VariableFrame.before
#print axioms JsProof.Test262.VariableFrame.prior
#print axioms JsProof.Test262.VariableFrame.initialized_early
#print axioms JsProof.Test262.VariableFrame.missing
#print axioms JsProof.Test262.VariableFrame.andThen
#print axioms JsProof.Test262.VariableFrame.eager_iff
#print axioms JsProof.Test262.VariableFrame.even_false
#print axioms JsProof.Test262.VariableFrame.comparePrior
#print axioms JsProof.Test262.VariableFrame.setAfter
#print axioms JsProof.Test262.VariableFrame.compareLast
#print axioms JsProof.Test262.VariableFrame.late
#print axioms JsProof.Test262.VariableFrame.initialized_late
#print axioms JsProof.Test262.VariableFrame.final_overwrite
#print axioms JsProof.Test262.VariableFrame.runChoices
#print axioms JsProof.Test262.VariableFrame.choices_iff
#print axioms JsProof.Test262.VariableFrame.Selection
#print axioms JsProof.Test262.VariableFrame.slots
#print axioms JsProof.Test262.VariableFrame.begin
#print axioms JsProof.Test262.VariableFrame.named
#print axioms JsProof.Test262.VariableFrame.duplicate_instantiated_once
#print axioms JsProof.Test262.VariableFrame.Closure
#print axioms JsProof.Test262.VariableFrame.allocateFunction
#print axioms JsProof.Test262.VariableFrame.choose
#print axioms JsProof.Test262.VariableFrame.identifier
#print axioms JsProof.Test262.VariableFrame.metadata
#print axioms JsProof.Test262.VariableFrame.invoke
#print axioms JsProof.Test262.VariableFrame.captured
#print axioms JsProof.Test262.VariableFrame.installed
#print axioms JsProof.Test262.VariableFrame.selected
#print axioms JsProof.Test262.VariableFrame.runSelection
#print axioms JsProof.Test262.VariableFrame.selection_iff
#print axioms JsProof.Test262.VariableFrame.sharedObject
#print axioms JsProof.Test262.VariableFrame.probes
#print axioms JsProof.Test262.VariableFrame.actual
#print axioms JsProof.Test262.VariableFrame.runFrames
#print axioms JsProof.Test262.VariableFrame.frames_iff
#print axioms JsProof.Test262.VariableFrame.Program
#print axioms JsProof.Test262.VariableFrame.execute
#print axioms JsProof.Test262.VariableFrame.expected
#print axioms JsProof.Test262.VariableFrame.comparisons
#print axioms JsProof.Test262.VariableFrame.execute_iff
#print axioms JsProof.Test262.VariableFrame.check
#print axioms JsProof.Test262.VariableFrame.completion
#print axioms JsProof.Test262.VariableFrame.completed
#print axioms JsProof.Test262.VariableFrame.Observed
#print axioms JsProof.Test262.VariableFrame.check_iff
#print axioms JsProof.Test262.VariableFrame.lex
#print axioms JsProof.Test262.VariableFrame.Reader
#print axioms JsProof.Test262.VariableFrame.failed
#print axioms JsProof.Test262.VariableFrame.id
#print axioms JsProof.Test262.VariableFrame.introCall
#print axioms JsProof.Test262.VariableFrame.finishCall
#print axioms JsProof.Test262.VariableFrame.assignment
#print axioms JsProof.Test262.VariableFrame.inside
#print axioms JsProof.Test262.VariableFrame.probe
#print axioms JsProof.Test262.VariableFrame.round
#print axioms JsProof.Test262.VariableFrame.frames
#print axioms JsProof.Test262.VariableFrame.closure
#print axioms JsProof.Test262.VariableFrame.chooseRead
#print axioms JsProof.Test262.VariableFrame.question
#print axioms JsProof.Test262.VariableFrame.comparisonFailure
#print axioms JsProof.Test262.VariableFrame.choices
#print axioms JsProof.Test262.VariableFrame.parse
#print axioms JsProof.Test262.VariableFrame.Pass
#print axioms JsProof.Test262.VariableFrame.pass_both
#print axioms JsProof.Test262.VariableFrame.replay
#print axioms JsProof.Test262.VariableFrame.Tests.right_mismatch_only
#print axioms JsProof.Test262.VariableFrame.Tests.shared_updates
#print axioms JsProof.Test262.VariableFrame.Tests.selects_then
#print axioms JsProof.Test262.VariableFrame.Tests.selects_wrong
#print axioms JsProof.Test262.VariableFrame.Tests.asi_return
#print axioms JsProof.Test262.VariableFrame.Tests.weak_guard
#print axioms JsProof.Test262.VariableFrame.Tests.both_wrong
#print axioms JsProof.Test262.VariableFrame.Tests.logical_different
#print axioms JsProof.Test262.VariableFrame.Tests.trailing_assignment
#print axioms JsProof.Test262.VariableFrame.Tests.no_local_change
