import Test262StringPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringPair.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem eight_bit : test "var str='\\x61'+'\\u0062'; if(str!=='ab'){throw new Test262Error('bad'+(str));}" = true := by kernel_rfl
theorem two_units : test "var __str='\\uD83D\\uDE00'; if(__str.length!==2){throw new Test262Error('bad');}" = true := by kernel_rfl
theorem code_point : test "var __str='\\uD83D\\uDE00'; if(__str.length!==1){throw new Test262Error('bad');}" = false := by kernel_rfl
theorem retained : (run true [.declare "__delete" (.text [32])]).map Frame.completion =
    some (GeneratorMeta.str "use strict") := by kernel_rfl
theorem nested : test "var str='Q';var strObj=new String('Q');if(str.constructor!==strObj.constructor){throw new Test262Error('bad');}if(str!=strObj){throw new Test262Error('bad');}if(str===strObj){throw new Test262Error('bad');}if(typeof str == typeof strObj){throw new Test262Error('bad');}" = true := by kernel_rfl
theorem arguments : test "var str='';var strObj=new String;var strObj_=new String();if(str!=strObj_){throw new Test262Error('bad');}if(strObj===strObj_){throw new Test262Error('bad');}" = true := by kernel_rfl
theorem mismatch : test "var str='Z';var strObj=new String('x');if(str!=strObj){throw new Test262Error('bad');}" = false := by kernel_rfl
theorem distinct : test "var str='Z';var strObj=new String('Z');if(str!==strObj){throw new Test262Error('bad');}" = false := by kernel_rfl
theorem builtin : test "var str='test';if(str.constructor!==String){throw new Test262Error('bad'+(str.constructor));}" = true := by kernel_rfl
theorem missing : test "var str='';if(str!=strObj){throw new Test262Error('bad');}" = false := by kernel_rfl
theorem shadow : test "var String='';var strObj=new String();" = false := by kernel_rfl
theorem separated : test "var str='';if(str ! == ''){throw new Test262Error('bad');}" = false := by kernel_rfl
theorem restricted : test "var str='';if(str!==''){throw\nnew Test262Error('bad');}" = false := by kernel_rfl
theorem side_effect : test "var str='';if(str!==''){throw new Test262Error('bad'+(str()));}" = false := by kernel_rfl
theorem extra_arg : test "var strObj=new String('1',2);" = false := by kernel_rfl
theorem extra_stmt : test "var str='';str();" = false := by kernel_rfl
theorem blank : test "" = false := by kernel_rfl
theorem constructor_operand : test "var str='';if(str!=String){throw new Test262Error('bad');}" = false := by kernel_rfl


end JsProof.Test262.StringPair.Tests

#print axioms JsProof.Test262.StringPair.reads
#print axioms JsProof.Test262.StringPair.property
#print axioms JsProof.Test262.StringPair.ReadProperty
#print axioms JsProof.Test262.StringPair.property_iff
#print axioms JsProof.Test262.StringPair.Init
#print axioms JsProof.Test262.StringPair.ctor
#print axioms JsProof.Test262.StringPair.evaluate
#print axioms JsProof.Test262.StringPair.Evaluated
#print axioms JsProof.Test262.StringPair.evaluate_iff
#print axioms JsProof.Test262.StringPair.Env
#print axioms JsProof.Test262.StringPair.Operand
#print axioms JsProof.Test262.StringPair.operand
#print axioms JsProof.Test262.StringPair.Obtained
#print axioms JsProof.Test262.StringPair.operand_iff
#print axioms JsProof.Test262.StringPair.Comparison
#print axioms JsProof.Test262.StringPair.compareValues
#print axioms JsProof.Test262.StringPair.Converts
#print axioms JsProof.Test262.StringPair.Compared
#print axioms JsProof.Test262.StringPair.loose_iff
#print axioms JsProof.Test262.StringPair.strict_distinct
#print axioms JsProof.Test262.StringPair.compare_iff
#print axioms JsProof.Test262.StringPair.loose_unique
#print axioms JsProof.Test262.StringPair.two_comparisons
#print axioms JsProof.Test262.StringPair.Statement
#print axioms JsProof.Test262.StringPair.Program
#print axioms JsProof.Test262.StringPair.Frame
#print axioms JsProof.Test262.StringPair.start
#print axioms JsProof.Test262.StringPair.Frame.store
#print axioms JsProof.Test262.StringPair.Frame.guarded
#print axioms JsProof.Test262.StringPair.step
#print axioms JsProof.Test262.StringPair.Step
#print axioms JsProof.Test262.StringPair.step_iff
#print axioms JsProof.Test262.StringPair.runFrom
#print axioms JsProof.Test262.StringPair.Steps
#print axioms JsProof.Test262.StringPair.runFrom_iff
#print axioms JsProof.Test262.StringPair.run
#print axioms JsProof.Test262.StringPair.Runs
#print axioms JsProof.Test262.StringPair.run_iff
#print axioms JsProof.Test262.StringPair.deterministic
#print axioms JsProof.Test262.StringPair.sawGuard
#print axioms JsProof.Test262.StringPair.completion
#print axioms JsProof.Test262.StringPair.only_vars
#print axioms JsProof.Test262.StringPair.checked_completion
#print axioms JsProof.Test262.StringPair.ensure_keeps_bindings
#print axioms JsProof.Test262.StringPair.Tokens
#print axioms JsProof.Test262.StringPair.part
#print axioms JsProof.Test262.StringPair.lex
#print axioms JsProof.Test262.StringPair.scanned
#print axioms JsProof.Test262.StringPair.Read.binder
#print axioms JsProof.Test262.StringPair.Read.init
#print axioms JsProof.Test262.StringPair.Read.reference
#print axioms JsProof.Test262.StringPair.Read.operand
#print axioms JsProof.Test262.StringPair.Read.comparison
#print axioms JsProof.Test262.StringPair.Read.permitted
#print axioms JsProof.Test262.StringPair.Read.suffix
#print axioms JsProof.Test262.StringPair.Read.diagnostic
#print axioms JsProof.Test262.StringPair.Read.statement
#print axioms JsProof.Test262.StringPair.Read.program
#print axioms JsProof.Test262.StringPair.parse
#print axioms JsProof.Test262.StringPair.succeeds
#print axioms JsProof.Test262.StringPair.check
#print axioms JsProof.Test262.StringPair.Effects
#print axioms JsProof.Test262.StringPair.succeeds_iff
#print axioms JsProof.Test262.StringPair.check_iff
#print axioms JsProof.Test262.StringPair.Pass
#print axioms JsProof.Test262.StringPair.pass_both
#print axioms JsProof.Test262.StringPair.replay
#print axioms JsProof.Test262.StringPair.Tests.eight_bit
#print axioms JsProof.Test262.StringPair.Tests.two_units
#print axioms JsProof.Test262.StringPair.Tests.code_point
#print axioms JsProof.Test262.StringPair.Tests.retained
#print axioms JsProof.Test262.StringPair.Tests.nested
#print axioms JsProof.Test262.StringPair.Tests.arguments
#print axioms JsProof.Test262.StringPair.Tests.mismatch
#print axioms JsProof.Test262.StringPair.Tests.distinct
#print axioms JsProof.Test262.StringPair.Tests.builtin
#print axioms JsProof.Test262.StringPair.Tests.missing
#print axioms JsProof.Test262.StringPair.Tests.shadow
#print axioms JsProof.Test262.StringPair.Tests.separated
#print axioms JsProof.Test262.StringPair.Tests.restricted
#print axioms JsProof.Test262.StringPair.Tests.side_effect
#print axioms JsProof.Test262.StringPair.Tests.extra_arg
#print axioms JsProof.Test262.StringPair.Tests.extra_stmt
#print axioms JsProof.Test262.StringPair.Tests.blank
#print axioms JsProof.Test262.StringPair.Tests.constructor_operand
