import Test262CompletionFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.Completions.Flow.Tests


def acceptable {α} (d : Driver α) (strict : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match parse ts with
    | some tests => check d strict tests
    | none => false
  | .error _ => false

def compare (body expected : String) :=
  "assert.sameValue(eval('" ++ body ++ "'), " ++ expected ++ ");"


theorem match_after_default :
    acceptable (driver false) true (compare
      "27;switch(42){default:9;case 41:4;case 42:33;break;case 43:12;}" "33") = true :=
  by kernel_rfl

theorem finally_replaces :
    acceptable (driver false) false
      "var completion=eval(\"for(var i=0;i<2;++i){if(i){try{throw null;}catch(e){5;}finally{continue;}} 'lost';}\");assert.sameValue(completion, undefined);" = true :=
  by kernel_rfl

theorem matching_continue :
    acceptable (driver false) false (compare
      "var a;1;outer:do{for(a of [6]){11;continue outer;}24;}while(false)" "11") = true :=
  by kernel_rfl

theorem skip_null :
    acceptable (driver false) true (compare "17;for(var a in null){7;}" "undefined") = true :=
  by kernel_rfl

theorem preserves_catch :
    acceptable (driver false) true (compare
      "9;try{throw null;}catch(err){34;}finally{8;}" "34") = true := by kernel_rfl

theorem overrides_catch :
    acceptable (driver false) true (compare
      "do{try{throw null;}catch(err){34;}finally{8;break;}}while(false)" "8") = true :=
  by kernel_rfl

theorem nonstrict :
    acceptable (driver true) false (compare "17;with({}){}" "undefined") = true :=
  by kernel_rfl

theorem strict_with :
    acceptable (driver true) true (compare "with({}){}" "undefined") = false := by kernel_rfl

theorem strict_directive :
    acceptable (driver true) false
      (compare "\"use strict\";with({}){}" "undefined") = false := by kernel_rfl

theorem skips_update_on_break :
    acceptable (driver false) false
      (compare "for(var i=0;i<2;++i){5;break;}" "5") = true := by kernel_rfl

theorem final_false_after_decrement :
    acceptable (driver false) true
      (compare "var count=3;while(count-=1){7;}" "7") = true := by kernel_rfl

theorem loop_carry :
    acceptable (driver false) false
      (compare "for(var run=true;run;run=false){47;continue;}" "47") = true :=
  by kernel_rfl

theorem abrupt_empty :
    acceptable (driver false) false
      (compare "do{17;if(true){break;}}while(false)" "17") = false := by kernel_rfl

theorem protected_with :
    acceptable (driver true) false
      (compare "do{17;with({}){break;}}while(false)" "undefined") = true := by kernel_rfl

theorem duplicate_default :
    acceptable (driver false) false
      (compare "switch(1){default:case 1:default:}" "undefined") = false := by kernel_rfl

theorem bad_label :
    acceptable (driver false) false
      (compare "if(false){break outer;}" "undefined") = false := by kernel_rfl

theorem no_loop_continue :
    acceptable (driver false) false
      (compare "test262id: {continue test262id;}" "undefined") = false := by kernel_rfl

theorem missing_scope :
    acceptable (driver false) false
      (compare "for(missing of [0]){}" "undefined") = false := by kernel_rfl

theorem budget_cut :
    acceptable (driver false) false
      (compare "while(true){1;}" "1") = false := by kernel_rfl

theorem no_throw_line_break :
    acceptable (driver false) false
      (compare "try{throw\\nnull;}catch(e){}" "undefined") = false := by kernel_rfl

theorem no_uncaught_throw :
    acceptable (driver false) false
      (compare "try{throw null;}finally{4;}" "4") = false := by kernel_rfl

theorem no_fake_clause :
    acceptable (driver false) false
      (compare "switch(3){case 3:5;default:}bad;" "5") = false := by kernel_rfl


end JsProof.Test262.Completions.Flow.Tests

#print axioms JsProof.Test262.Completions.Flow.Condition
#print axioms JsProof.Test262.Completions.Flow.Mutation
#print axioms JsProof.Test262.Completions.Flow.Collection
#print axioms JsProof.Test262.Completions.Flow.Collection.enumerate
#print axioms JsProof.Test262.Completions.Flow.Collection.closable
#print axioms JsProof.Test262.Completions.Flow.Statement
#print axioms JsProof.Test262.Completions.Flow.Script
#print axioms JsProof.Test262.Completions.Flow.number
#print axioms JsProof.Test262.Completions.Flow.Condition.run
#print axioms JsProof.Test262.Completions.Flow.Mutation.run
#print axioms JsProof.Test262.Completions.Flow.prepare
#print axioms JsProof.Test262.Completions.Flow.decrement
#print axioms JsProof.Test262.Completions.Flow.stop
#print axioms JsProof.Test262.Completions.Flow.carry
#print axioms JsProof.Test262.Completions.Flow.normal_continue
#print axioms JsProof.Test262.Completions.Flow.stop_unlabeled
#print axioms JsProof.Test262.Completions.Flow.stop_outer
#print axioms JsProof.Test262.Completions.Flow.doOnce
#print axioms JsProof.Test262.Completions.Flow.once_exit
#print axioms JsProof.Test262.Completions.Flow.once_resume
#print axioms JsProof.Test262.Completions.Flow.Edge
#print axioms JsProof.Test262.Completions.Flow.Loop
#print axioms JsProof.Test262.Completions.Flow.Loop.round
#print axioms JsProof.Test262.Completions.Flow.Loop.run
#print axioms JsProof.Test262.Completions.Flow.Iterations
#print axioms JsProof.Test262.Completions.Flow.false_test
#print axioms JsProof.Test262.Completions.Flow.abrupt_test
#print axioms JsProof.Test262.Completions.Flow.continued_test
#print axioms JsProof.Test262.Completions.Flow.Iterations.replay
#print axioms JsProof.Test262.Completions.Flow.run_iff
#print axioms JsProof.Test262.Completions.Flow.Iterations.unique
#print axioms JsProof.Test262.Completions.Flow.Iterations.budget
#print axioms JsProof.Test262.Completions.Flow.Entries
#print axioms JsProof.Test262.Completions.Flow.Entries.close
#print axioms JsProof.Test262.Completions.Flow.Entries.run
#print axioms JsProof.Test262.Completions.Flow.Enumerated
#print axioms JsProof.Test262.Completions.Flow.Enumerated.replay
#print axioms JsProof.Test262.Completions.Flow.entries_iff
#print axioms JsProof.Test262.Completions.Flow.closes_array
#print axioms JsProof.Test262.Completions.Flow.skips_close
#print axioms JsProof.Test262.Completions.Flow.sequence
#print axioms JsProof.Test262.Completions.Flow.Listed
#print axioms JsProof.Test262.Completions.Flow.Listed.replay
#print axioms JsProof.Test262.Completions.Flow.sequence_iff
#print axioms JsProof.Test262.Completions.Flow.appended
#print axioms JsProof.Test262.Completions.Flow.cutShort
#print axioms JsProof.Test262.Completions.Flow.protect
#print axioms JsProof.Test262.Completions.Flow.selected
#print axioms JsProof.Test262.Completions.Flow.handle
#print axioms JsProof.Test262.Completions.Flow.finalize
#print axioms JsProof.Test262.Completions.Flow.branch
#print axioms JsProof.Test262.Completions.Flow.caught
#print axioms JsProof.Test262.Completions.Flow.no_catch
#print axioms JsProof.Test262.Completions.Flow.cleanup_result
#print axioms JsProof.Test262.Completions.Flow.Clause
#print axioms JsProof.Test262.Completions.Flow.fromKey
#print axioms JsProof.Test262.Completions.Flow.chooseCases
#print axioms JsProof.Test262.Completions.Flow.ignore_prefix
#print axioms JsProof.Test262.Completions.Flow.no_key
#print axioms JsProof.Test262.Completions.Flow.first_key
#print axioms JsProof.Test262.Completions.Flow.chooses_default
#print axioms JsProof.Test262.Completions.Flow.clause
#print axioms JsProof.Test262.Completions.Flow.dispatch
#print axioms JsProof.Test262.Completions.Flow.miss_all
#print axioms JsProof.Test262.Completions.Flow.dispatch_iff
#print axioms JsProof.Test262.Completions.Flow.fallthrough
#print axioms JsProof.Test262.Completions.Flow.ends_early
#print axioms JsProof.Test262.Completions.Flow.level
#print axioms JsProof.Test262.Completions.Flow.evaluate
#print axioms JsProof.Test262.Completions.Flow.Script.run
#print axioms JsProof.Test262.Completions.Flow.script_iff
#print axioms JsProof.Test262.Completions.Flow.loop_iff
#print axioms JsProof.Test262.Completions.Flow.finalize_iff
#print axioms JsProof.Test262.Completions.Flow.final_priority
#print axioms JsProof.Test262.Completions.Flow.variableName
#print axioms JsProof.Test262.Completions.Flow.declared
#print axioms JsProof.Test262.Completions.Flow.Context
#print axioms JsProof.Test262.Completions.Flow.Parser
#print axioms JsProof.Test262.Completions.Flow.Context.name
#print axioms JsProof.Test262.Completions.Flow.condition
#print axioms JsProof.Test262.Completions.Flow.assignment
#print axioms JsProof.Test262.Completions.Flow.optionalInitial
#print axioms JsProof.Test262.Completions.Flow.update
#print axioms JsProof.Test262.Completions.Flow.enumeration
#print axioms JsProof.Test262.Completions.Flow.Header
#print axioms JsProof.Test262.Completions.Flow.counted
#print axioms JsProof.Test262.Completions.Flow.header
#print axioms JsProof.Test262.Completions.Flow.forLoop
#print axioms JsProof.Test262.Completions.Flow.endList
#print axioms JsProof.Test262.Completions.Flow.statements
#print axioms JsProof.Test262.Completions.Flow.block
#print axioms JsProof.Test262.Completions.Flow.clauseHead
#print axioms JsProof.Test262.Completions.Flow.clauses
#print axioms JsProof.Test262.Completions.Flow.switchBlock
#print axioms JsProof.Test262.Completions.Flow.catchBlock
#print axioms JsProof.Test262.Completions.Flow.attempt
#print axioms JsProof.Test262.Completions.Flow.branchBody
#print axioms JsProof.Test262.Completions.Flow.once
#print axioms JsProof.Test262.Completions.Flow.jump
#print axioms JsProof.Test262.Completions.Flow.parseAt
#print axioms JsProof.Test262.Completions.Flow.readAt
#print axioms JsProof.Test262.Completions.Flow.hasWith
#print axioms JsProof.Test262.Completions.Flow.hasControl
#print axioms JsProof.Test262.Completions.Flow.directive
#print axioms JsProof.Test262.Completions.Flow.read
#print axioms JsProof.Test262.Completions.Flow.driver
#print axioms JsProof.Test262.Completions.Flow.refused_with
#print axioms JsProof.Test262.Completions.Flow.parsed
#print axioms JsProof.Test262.Completions.Flow.Refines
#print axioms JsProof.Test262.Completions.Flow.Grows
#print axioms JsProof.Test262.Completions.Flow.Listed.refine
#print axioms JsProof.Test262.Completions.Flow.sequence_refine
#print axioms JsProof.Test262.Completions.Flow.switch_refine
#print axioms JsProof.Test262.Completions.Flow.once_refine
#print axioms JsProof.Test262.Completions.Flow.each_refine
#print axioms JsProof.Test262.Completions.Flow.round_refine
#print axioms JsProof.Test262.Completions.Flow.iterations_refine
#print axioms JsProof.Test262.Completions.Flow.counted_refine
#print axioms JsProof.Test262.Completions.Flow.protect_refine
#print axioms JsProof.Test262.Completions.Flow.branch_refine
#print axioms JsProof.Test262.Completions.Flow.catch_refine
#print axioms JsProof.Test262.Completions.Flow.final_refine
#print axioms JsProof.Test262.Completions.Flow.level_refine
#print axioms JsProof.Test262.Completions.Flow.evaluation_grows
#print axioms JsProof.Test262.Completions.Flow.Script.grows
#print axioms JsProof.Test262.Completions.Flow.withBudget
#print axioms JsProof.Test262.Completions.Flow.higher
#print axioms JsProof.Test262.Completions.Flow.higher_sequence
#print axioms JsProof.Test262.Completions.Flow.stable
#print axioms JsProof.Test262.Completions.Flow.admission
#print axioms JsProof.Test262.Completions.Flow.no_strict_with
#print axioms JsProof.Test262.Completions.Flow.Tests.match_after_default
#print axioms JsProof.Test262.Completions.Flow.Tests.finally_replaces
#print axioms JsProof.Test262.Completions.Flow.Tests.matching_continue
#print axioms JsProof.Test262.Completions.Flow.Tests.skip_null
#print axioms JsProof.Test262.Completions.Flow.Tests.preserves_catch
#print axioms JsProof.Test262.Completions.Flow.Tests.overrides_catch
#print axioms JsProof.Test262.Completions.Flow.Tests.nonstrict
#print axioms JsProof.Test262.Completions.Flow.Tests.strict_with
#print axioms JsProof.Test262.Completions.Flow.Tests.strict_directive
#print axioms JsProof.Test262.Completions.Flow.Tests.skips_update_on_break
#print axioms JsProof.Test262.Completions.Flow.Tests.final_false_after_decrement
#print axioms JsProof.Test262.Completions.Flow.Tests.loop_carry
#print axioms JsProof.Test262.Completions.Flow.Tests.abrupt_empty
#print axioms JsProof.Test262.Completions.Flow.Tests.protected_with
#print axioms JsProof.Test262.Completions.Flow.Tests.duplicate_default
#print axioms JsProof.Test262.Completions.Flow.Tests.bad_label
#print axioms JsProof.Test262.Completions.Flow.Tests.no_loop_continue
#print axioms JsProof.Test262.Completions.Flow.Tests.missing_scope
#print axioms JsProof.Test262.Completions.Flow.Tests.budget_cut
#print axioms JsProof.Test262.Completions.Flow.Tests.no_throw_line_break
#print axioms JsProof.Test262.Completions.Flow.Tests.no_uncaught_throw
#print axioms JsProof.Test262.Completions.Flow.Tests.no_fake_clause
