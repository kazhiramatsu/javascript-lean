import Test262VariableHoist
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.VariableHoist.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


def guarded (s : String) :=
  "try{" ++ s ++ "}catch(e){throw new Test262Error('bad'+e.message);};"

theorem trailing : accepted .both (guarded "q=q;" ++ "for(;;){break;var q;}") = true := by kernel_rfl

theorem late : accepted .sloppy ("assert.throws(ReferenceError,function(){z=z;});eval('var z');" ++
    guarded "z=z;") = true := by kernel_rfl

theorem repeated :
    accepted .both (guarded "i=i;j=j;" ++ "try{var i;}catch(e){var j;};") = true := by kernel_rfl

theorem nested :
    accepted .both (guarded "i=i;" ++ guarded "j=j;" ++
      "try{var i;}catch(e){try{var i;}catch(e){var j;}}") = true := by kernel_rfl

theorem no_unresolved :
    accepted .both (guarded "i=i;j=j;" ++ "try{var i;}catch(e){var i;}") = false := by kernel_rfl

theorem wrong_target :
    accepted .both (guarded "r=r;" ++ "for(;;){break;var q;}") = false := by kernel_rfl

theorem no_reassignment :
    accepted .both (guarded "q=r;" ++ "for(;;){break;var q;}") = false := by kernel_rfl

theorem no_global_collision :
    accepted .both (guarded "assert=assert;" ++ "for(;;){break;var assert;}") = false := by kernel_rfl

theorem no_extra_effect :
    accepted .both (guarded "u=u;" ++ "do var u=5;while(false);") = false := by kernel_rfl

theorem no_lexical :
    accepted .both (guarded "q=q;" ++ "for(;;){break;let q;}") = false := by kernel_rfl

theorem no_infinite :
    accepted .both (guarded "q=q;" ++ "for(;;){continue;var q;}") = false := by kernel_rfl

theorem no_eval_mismatch :
    accepted .sloppy ("assert.throws(ReferenceError,function(){z=z;});eval('var y');" ++
      guarded "z=z;") = false := by kernel_rfl

theorem no_strict_leak :
    accepted .both ("assert.throws(ReferenceError,function(){z=z;});eval('var z');" ++
      guarded "z=z;") = false := by kernel_rfl

theorem no_source_tail :
    accepted .sloppy ("assert.throws(ReferenceError,function(){z=z;});eval('var z;z=4;');" ++
      guarded "z=z;") = false := by kernel_rfl

theorem no_line_break :
    accepted .both "try{x=x;}catch(e){throw\nnew Test262Error('o');}for(var x;;){break;}" = false :=
  by kernel_rfl

end JsProof.Test262.VariableHoist.Tests

#print axioms JsProof.Test262.VariableHoist.put_same
#print axioms JsProof.Test262.VariableHoist.variableSlot
#print axioms JsProof.Test262.VariableHoist.reserve
#print axioms JsProof.Test262.VariableHoist.reserve_matches
#print axioms JsProof.Test262.VariableHoist.populate
#print axioms JsProof.Test262.VariableHoist.retained
#print axioms JsProof.Test262.VariableHoist.unchanged
#print axioms JsProof.Test262.VariableHoist.introduced
#print axioms JsProof.Test262.VariableHoist.allocate
#print axioms JsProof.Test262.VariableHoist.binding_iff
#print axioms JsProof.Test262.VariableHoist.absent_iff
#print axioms JsProof.Test262.VariableHoist.Action
#print axioms JsProof.Test262.VariableHoist.reference
#print axioms JsProof.Test262.VariableHoist.failure
#print axioms JsProof.Test262.VariableHoist.selfAssign
#print axioms JsProof.Test262.VariableHoist.self_bound
#print axioms JsProof.Test262.VariableHoist.self_missing
#print axioms JsProof.Test262.VariableHoist.copies
#print axioms JsProof.Test262.VariableHoist.observe
#print axioms JsProof.Test262.VariableHoist.success
#print axioms JsProof.Test262.VariableHoist.failed
#print axioms JsProof.Test262.VariableHoist.ready
#print axioms JsProof.Test262.VariableHoist.ready_iff
#print axioms JsProof.Test262.VariableHoist.missing
#print axioms JsProof.Test262.VariableHoist.reads
#print axioms JsProof.Test262.VariableHoist.observation
#print axioms JsProof.Test262.VariableHoist.success_iff
#print axioms JsProof.Test262.VariableHoist.Layout
#print axioms JsProof.Test262.VariableHoist.declarations
#print axioms JsProof.Test262.VariableHoist.reached
#print axioms JsProof.Test262.VariableHoist.reached_bound
#print axioms JsProof.Test262.VariableHoist.catch_bound
#print axioms JsProof.Test262.VariableHoist.after_break_bound
#print axioms JsProof.Test262.VariableHoist.stop
#print axioms JsProof.Test262.VariableHoist.forever
#print axioms JsProof.Test262.VariableHoist.once
#print axioms JsProof.Test262.VariableHoist.stops
#print axioms JsProof.Test262.VariableHoist.one_iteration
#print axioms JsProof.Test262.VariableHoist.execute
#print axioms JsProof.Test262.VariableHoist.slot
#print axioms JsProof.Test262.VariableHoist.no_effect
#print axioms JsProof.Test262.VariableHoist.bare_does_not_initialize
#print axioms JsProof.Test262.VariableHoist.Program
#print axioms JsProof.Test262.VariableHoist.Mode
#print axioms JsProof.Test262.VariableHoist.family
#print axioms JsProof.Test262.VariableHoist.allReady
#print axioms JsProof.Test262.VariableHoist.Passed
#print axioms JsProof.Test262.VariableHoist.allReady_iff
#print axioms JsProof.Test262.VariableHoist.duringEval
#print axioms JsProof.Test262.VariableHoist.during_eval
#print axioms JsProof.Test262.VariableHoist.check
#print axioms JsProof.Test262.VariableHoist.Observed
#print axioms JsProof.Test262.VariableHoist.check_iff
#print axioms JsProof.Test262.VariableHoist.performed_before
#print axioms JsProof.Test262.VariableHoist.delayed_change
#print axioms JsProof.Test262.VariableHoist.identifier
#print axioms JsProof.Test262.VariableHoist.self
#print axioms JsProof.Test262.VariableHoist.sequence
#print axioms JsProof.Test262.VariableHoist.boundary
#print axioms JsProof.Test262.VariableHoist.optionalSemi
#print axioms JsProof.Test262.VariableHoist.assertion
#print axioms JsProof.Test262.VariableHoist.layout
#print axioms JsProof.Test262.VariableHoist.lastLayout
#print axioms JsProof.Test262.VariableHoist.tail
#print axioms JsProof.Test262.VariableHoist.scriptProgram
#print axioms JsProof.Test262.VariableHoist.nested
#print axioms JsProof.Test262.VariableHoist.delayed
#print axioms JsProof.Test262.VariableHoist.read
#print axioms JsProof.Test262.VariableHoist.selected
#print axioms JsProof.Test262.VariableHoist.allowed
#print axioms JsProof.Test262.VariableHoist.Pass
#print axioms JsProof.Test262.VariableHoist.pass_both
#print axioms JsProof.Test262.VariableHoist.pass_sloppy
#print axioms JsProof.Test262.VariableHoist.replay
#print axioms JsProof.Test262.VariableHoist.no_strict_eval
#print axioms JsProof.Test262.VariableHoist.Tests.trailing
#print axioms JsProof.Test262.VariableHoist.Tests.late
#print axioms JsProof.Test262.VariableHoist.Tests.repeated
#print axioms JsProof.Test262.VariableHoist.Tests.nested
#print axioms JsProof.Test262.VariableHoist.Tests.no_unresolved
#print axioms JsProof.Test262.VariableHoist.Tests.wrong_target
#print axioms JsProof.Test262.VariableHoist.Tests.no_reassignment
#print axioms JsProof.Test262.VariableHoist.Tests.no_global_collision
#print axioms JsProof.Test262.VariableHoist.Tests.no_extra_effect
#print axioms JsProof.Test262.VariableHoist.Tests.no_lexical
#print axioms JsProof.Test262.VariableHoist.Tests.no_infinite
#print axioms JsProof.Test262.VariableHoist.Tests.no_eval_mismatch
#print axioms JsProof.Test262.VariableHoist.Tests.no_strict_leak
#print axioms JsProof.Test262.VariableHoist.Tests.no_source_tail
#print axioms JsProof.Test262.VariableHoist.Tests.no_line_break
