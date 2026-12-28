import Test262BranchValue
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.BranchValue.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def choose (x expected : String) :=
  "if((" ++ x ++ ")!==" ++ expected ++ "){throw new Test262Error('selection');}"

def caughtSource (first extra : String) :=
  "try{" ++ first ++ ";throw new Test262Error('not reached'+(" ++ extra
  ++ "));}catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error('bad'+(e));}}"

theorem absent_condition :
    accepts (caughtSource "z?'x':y" "1?2:3") = true := by kernel_rfl

theorem distinct_boxes :
    accepts ("var x=new Boolean(false);var y=new Number(NaN);var z=new String('abc');"
      ++ choose "x?y:z" "y" ++ choose "y?z:x" "z") = true := by kernel_rfl

theorem no_late_error :
    accepts (caughtSource "true?true:z" "x?y:z") = false := by kernel_rfl

theorem intervening_var :
    accepts (choose "false?true:x" "undefined" ++ "var x=6;") = true := by kernel_rfl

theorem distinct_equal_payloads :
    accepts ("var x=new Boolean(false);var y=new Boolean(false);" ++ choose "x?x:y" "y") =
      false := by kernel_rfl

theorem skipped_name :
    accepts ("var y=new Object();" ++ choose "true?y:x" "y") = true := by kernel_rfl

theorem missing_selected :
    accepts ("var y=new Object();" ++ choose "false?y:x" "y") = false := by kernel_rfl

theorem missing_expected :
    accepts (choose "false?true:undefined" "z") = false := by kernel_rfl

theorem no_vacuous : accepts "var x=4;" = false := by kernel_rfl

theorem numbers :
    accepts (choose "NaN?1:0" "NaN") = false := by kernel_rfl

theorem bad_brand :
    accepts ("var x=new Number('1');" ++ choose "x?1:0" "1") = false := by kernel_rfl

theorem no_lost_fraction :
    accepts ("var x=new Number(1.2);" ++ choose "x?1:0" "1") = false := by kernel_rfl

theorem incomplete_failure :
    accepts "if((true?1:2)!==1){throw\nnew Test262Error('unused');}" = false := by kernel_rfl


end JsProof.Test262.BranchValue.Tests

#print axioms JsProof.Test262.BranchValue.Atom
#print axioms JsProof.Test262.BranchValue.Branch
#print axioms JsProof.Test262.BranchValue.Branch.tree
#print axioms JsProof.Test262.BranchValue.get
#print axioms JsProof.Test262.BranchValue.sameName
#print axioms JsProof.Test262.BranchValue.otherName
#print axioms JsProof.Test262.BranchValue.read
#print axioms JsProof.Test262.BranchValue.modes
#print axioms JsProof.Test262.BranchValue.value
#print axioms JsProof.Test262.BranchValue.read_result
#print axioms JsProof.Test262.BranchValue.selected
#print axioms JsProof.Test262.BranchValue.choice
#print axioms JsProof.Test262.BranchValue.error_iff
#print axioms JsProof.Test262.BranchValue.selected_iff
#print axioms JsProof.Test262.BranchValue.demanded
#print axioms JsProof.Test262.BranchValue.Init
#print axioms JsProof.Test262.BranchValue.build
#print axioms JsProof.Test262.BranchValue.Made
#print axioms JsProof.Test262.BranchValue.build_iff
#print axioms JsProof.Test262.BranchValue.wrap
#print axioms JsProof.Test262.BranchValue.object_new
#print axioms JsProof.Test262.BranchValue.constructed_truth
#print axioms JsProof.Test262.BranchValue.boxedTest
#print axioms JsProof.Test262.BranchValue.object_identity
#print axioms JsProof.Test262.BranchValue.Command
#print axioms JsProof.Test262.BranchValue.Program
#print axioms JsProof.Test262.BranchValue.seed
#print axioms JsProof.Test262.BranchValue.declared
#print axioms JsProof.Test262.BranchValue.hoisted
#print axioms JsProof.Test262.BranchValue.step
#print axioms JsProof.Test262.BranchValue.Done
#print axioms JsProof.Test262.BranchValue.literal_iff
#print axioms JsProof.Test262.BranchValue.step_iff
#print axioms JsProof.Test262.BranchValue.run
#print axioms JsProof.Test262.BranchValue.Series
#print axioms JsProof.Test262.BranchValue.run_iff
#print axioms JsProof.Test262.BranchValue.observes
#print axioms JsProof.Test262.BranchValue.result
#print axioms JsProof.Test262.BranchValue.finish
#print axioms JsProof.Test262.BranchValue.after
#print axioms JsProof.Test262.BranchValue.errorId
#print axioms JsProof.Test262.BranchValue.instanceTest
#print axioms JsProof.Test262.BranchValue.referenceShape
#print axioms JsProof.Test262.BranchValue.Caught
#print axioms JsProof.Test262.BranchValue.caught_iff
#print axioms JsProof.Test262.BranchValue.Caught.demand
#print axioms JsProof.Test262.BranchValue.check
#print axioms JsProof.Test262.BranchValue.Effects
#print axioms JsProof.Test262.BranchValue.check_iff
#print axioms JsProof.Test262.BranchValue.lex
#print axioms JsProof.Test262.BranchValue.Read.name
#print axioms JsProof.Test262.BranchValue.Read.scalar
#print axioms JsProof.Test262.BranchValue.Read.atom
#print axioms JsProof.Test262.BranchValue.Read.branch
#print axioms JsProof.Test262.BranchValue.Read.argument
#print axioms JsProof.Test262.BranchValue.Read.failure
#print axioms JsProof.Test262.BranchValue.Read.command
#print axioms JsProof.Test262.BranchValue.Read.sequence
#print axioms JsProof.Test262.BranchValue.Read.caught
#print axioms JsProof.Test262.BranchValue.Read.script
#print axioms JsProof.Test262.BranchValue.parse
#print axioms JsProof.Test262.BranchValue.parse_iff
#print axioms JsProof.Test262.BranchValue.Pass
#print axioms JsProof.Test262.BranchValue.pass_both
#print axioms JsProof.Test262.BranchValue.replay
#print axioms JsProof.Test262.BranchValue.Pass.effects
#print axioms JsProof.Test262.BranchValue.Tests.absent_condition
#print axioms JsProof.Test262.BranchValue.Tests.distinct_boxes
#print axioms JsProof.Test262.BranchValue.Tests.no_late_error
#print axioms JsProof.Test262.BranchValue.Tests.intervening_var
#print axioms JsProof.Test262.BranchValue.Tests.distinct_equal_payloads
#print axioms JsProof.Test262.BranchValue.Tests.skipped_name
#print axioms JsProof.Test262.BranchValue.Tests.missing_selected
#print axioms JsProof.Test262.BranchValue.Tests.missing_expected
#print axioms JsProof.Test262.BranchValue.Tests.no_vacuous
#print axioms JsProof.Test262.BranchValue.Tests.numbers
#print axioms JsProof.Test262.BranchValue.Tests.bad_brand
#print axioms JsProof.Test262.BranchValue.Tests.no_lost_fraction
#print axioms JsProof.Test262.BranchValue.Tests.incomplete_failure
