import Test262WithEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WithEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def failureBody := "{throw new Test262Error('bad');}"

def probe (cmp : String) := "if(" ++ cmp ++ ")" ++ failureBody

def assignment (op : String) :=
  "this.p1=7;var myObj={p1:{a:'q'},};eval(\"with(myObj){" ++ op ++ "}\");" ++
  probe "myObj.p1.a==='q'" ++ probe "myObj.p1.b!=='k'" ++ probe "myObj.p1===7"

def erased (op : String) :=
  "this.p1=7;var myObj={p1:function(){return 4;},del:false};eval(\"with(myObj){" ++
  op ++ "}\");try{" ++ probe "myObj.p1()===4" ++ "}catch(e){var x=2};" ++
  probe "x!==2" ++ probe "myObj.p1!==undefined" ++ probe "myObj.del!==true" ++ probe "myObj.p1===7"

theorem fresh_record : accepted (assignment "p1={b:'k'}") = true := by kernel_rfl
theorem removed_function : accepted (erased "del=delete p1") = true := by kernel_rfl

theorem changed_literal : accepted (assignment "p1={b:'x'}") = false := by kernel_rfl
theorem extra_effect : accepted (assignment "p1={b:'k'};p1=7;") = false := by kernel_rfl
theorem absent_brace : accepted (assignment "p1={b:'k'") = false := by kernel_rfl
theorem different_base : accepted (assignment "other={b:'k'}") = false := by kernel_rfl
theorem no_trailing : accepted (assignment "p1={b:'k'}" ++ "x=1;") = false := by kernel_rfl
theorem no_delete : accepted (erased "del=true") = false := by kernel_rfl
theorem different_delete : accepted (erased "del=delete del") = false := by kernel_rfl
theorem no_empty_handler : accepted (erased "") = false := by kernel_rfl

def scalar (expected : String) :=
  "this.p1='z';var myObj={p1:9,};eval('with(myObj){p1=8}');" ++
  probe ("myObj.p1!==" ++ expected) ++ probe "myObj.p1==='z'"

theorem scalar_ok : accepted (scalar "8") = true := by kernel_rfl
theorem scalar_bad : accepted (scalar "9") = false := by kernel_rfl

def declarationGap (separator : String) :=
  "this.p1='old';var myObj={p1:9,}" ++ separator ++
  "eval('with(myObj){p1=8}');" ++ probe "myObj.p1!==8" ++ probe "myObj.p1==='old'"

theorem insert_before_eval : accepted (declarationGap "\n") = true := by kernel_rfl
theorem insert_after_comment :
    accepted (declarationGap "/* line\nbreak */") = true := by kernel_rfl
theorem same_line_eval : accepted (declarationGap " ") = false := by kernel_rfl
theorem comment_without_line :
    accepted (declarationGap "/**/") = false := by kernel_rfl

def callBody (expr : String) :=
  "this.p1='z';var myObj={p1:function(){return 4;},};" ++
  "eval('with(myObj){p1=function(){return" ++ expr ++ ";}}');" ++
  probe "myObj.p1()!==3" ++ probe "myObj.p1==='z'"

theorem method_ok : accepted (callBody " 3") = true := by kernel_rfl
theorem method_newline : accepted (callBody "\\n3") = false := by kernel_rfl
theorem not_callee : accepted (callBody " f()") = false := by kernel_rfl

theorem value_not_error :
    recover (some ⟨.element,.number 7,2⟩)
      (initial (.number 1) (.triple 1 2 3) true true) = none := by kernel_rfl

theorem forbidden_mode (s) : ¬ Pass true s := no_strict s

end JsProof.Test262.WithEval.Tests

#print axioms JsProof.Test262.WithEval.Tests.insert_before_eval
#print axioms JsProof.Test262.WithEval.Tests.insert_after_comment
#print axioms JsProof.Test262.WithEval.Tests.same_line_eval
#print axioms JsProof.Test262.WithEval.Tests.comment_without_line

#print axioms JsProof.Test262.WithEval.context
#print axioms JsProof.Test262.WithEval.environment
#print axioms JsProof.Test262.WithEval.globalScope
#print axioms JsProof.Test262.WithEval.claim
#print axioms JsProof.Test262.WithEval.claim_iff
#print axioms JsProof.Test262.WithEval.RHS
#print axioms JsProof.Test262.WithEval.assign
#print axioms JsProof.Test262.WithEval.Assigned
#print axioms JsProof.Test262.WithEval.assign_iff
#print axioms JsProof.Test262.WithEval.fetch
#print axioms JsProof.Test262.WithEval.fetch_iff
#print axioms JsProof.Test262.WithEval.skips_mask
#print axioms JsProof.Test262.WithEval.Atom
#print axioms JsProof.Test262.WithEval.Atom.value
#print axioms JsProof.Test262.WithEval.Item
#print axioms JsProof.Test262.WithEval.Update
#print axioms JsProof.Test262.WithEval.Update.deleting
#print axioms JsProof.Test262.WithEval.Code
#print axioms JsProof.Test262.WithEval.Store
#print axioms JsProof.Test262.WithEval.functionObject
#print axioms JsProof.Test262.WithEval.Item.value
#print axioms JsProof.Test262.WithEval.Item.node
#print axioms JsProof.Test262.WithEval.Item.code
#print axioms JsProof.Test262.WithEval.allocate
#print axioms JsProof.Test262.WithEval.allocated
#print axioms JsProof.Test262.WithEval.holder
#print axioms JsProof.Test262.WithEval.global
#print axioms JsProof.Test262.WithEval.initial
#print axioms JsProof.Test262.WithEval.initial_objects
#print axioms JsProof.Test262.WithEval.scope
#print axioms JsProof.Test262.WithEval.enter
#print axioms JsProof.Test262.WithEval.removeProperty
#print axioms JsProof.Test262.WithEval.Update.name
#print axioms JsProof.Test262.WithEval.Update.rhs
#print axioms JsProof.Test262.WithEval.execute
#print axioms JsProof.Test262.WithEval.Executed
#print axioms JsProof.Test262.WithEval.execute_iff
#print axioms JsProof.Test262.WithEval.Item.nodes
#print axioms JsProof.Test262.WithEval.packed
#print axioms JsProof.Test262.WithEval.initial_shape
#print axioms JsProof.Test262.WithEval.entered
#print axioms JsProof.Test262.WithEval.removed
#print axioms JsProof.Test262.WithEval.deleted
#print axioms JsProof.Test262.WithEval.remove_effects
#print axioms JsProof.Test262.WithEval.after
#print axioms JsProof.Test262.WithEval.replacement
#print axioms JsProof.Test262.WithEval.replace_effects
#print axioms JsProof.Test262.WithEval.outside_preserved
#print axioms JsProof.Test262.WithEval.deleted_absent
#print axioms JsProof.Test262.WithEval.Access
#print axioms JsProof.Test262.WithEval.Probe
#print axioms JsProof.Test262.WithEval.codeAt
#print axioms JsProof.Test262.WithEval.get
#print axioms JsProof.Test262.WithEval.call
#print axioms JsProof.Test262.WithEval.called
#print axioms JsProof.Test262.WithEval.inspect
#print axioms JsProof.Test262.WithEval.evaluate
#print axioms JsProof.Test262.WithEval.missing_errors
#print axioms JsProof.Test262.WithEval.Check
#print axioms JsProof.Test262.WithEval.checkOne
#print axioms JsProof.Test262.WithEval.Holds
#print axioms JsProof.Test262.WithEval.checkOne_iff
#print axioms JsProof.Test262.WithEval.checks
#print axioms JsProof.Test262.WithEval.Checked
#print axioms JsProof.Test262.WithEval.checks_iff
#print axioms JsProof.Test262.WithEval.Recovery
#print axioms JsProof.Test262.WithEval.typeErrorValue
#print axioms JsProof.Test262.WithEval.attempt
#print axioms JsProof.Test262.WithEval.capture
#print axioms JsProof.Test262.WithEval.recover
#print axioms JsProof.Test262.WithEval.Recovered
#print axioms JsProof.Test262.WithEval.recover_iff
#print axioms JsProof.Test262.WithEval.Program
#print axioms JsProof.Test262.WithEval.Program.start
#print axioms JsProof.Test262.WithEval.run
#print axioms JsProof.Test262.WithEval.Observed
#print axioms JsProof.Test262.WithEval.check
#print axioms JsProof.Test262.WithEval.check_iff
#print axioms JsProof.Test262.WithEval.Reader
#print axioms JsProof.Test262.WithEval.atom
#print axioms JsProof.Test262.WithEval.item
#print axioms JsProof.Test262.WithEval.body
#print axioms JsProof.Test262.WithEval.decode
#print axioms JsProof.Test262.WithEval.nested
#print axioms JsProof.Test262.WithEval.complete_inner
#print axioms JsProof.Test262.WithEval.initializeObject
#print axioms JsProof.Test262.WithEval.Probe.expression
#print axioms JsProof.Test262.WithEval.failure
#print axioms JsProof.Test262.WithEval.verification
#print axioms JsProof.Test262.WithEval.writeChecks
#print axioms JsProof.Test262.WithEval.caught
#print axioms JsProof.Test262.WithEval.removeStart
#print axioms JsProof.Test262.WithEval.parse
#print axioms JsProof.Test262.WithEval.lex
#print axioms JsProof.Test262.WithEval.Pass
#print axioms JsProof.Test262.WithEval.pass_sloppy
#print axioms JsProof.Test262.WithEval.replay
#print axioms JsProof.Test262.WithEval.no_strict
#print axioms JsProof.Test262.WithEval.Tests.fresh_record
#print axioms JsProof.Test262.WithEval.Tests.removed_function
#print axioms JsProof.Test262.WithEval.Tests.changed_literal
#print axioms JsProof.Test262.WithEval.Tests.extra_effect
#print axioms JsProof.Test262.WithEval.Tests.absent_brace
#print axioms JsProof.Test262.WithEval.Tests.different_base
#print axioms JsProof.Test262.WithEval.Tests.no_trailing
#print axioms JsProof.Test262.WithEval.Tests.no_delete
#print axioms JsProof.Test262.WithEval.Tests.different_delete
#print axioms JsProof.Test262.WithEval.Tests.no_empty_handler
#print axioms JsProof.Test262.WithEval.Tests.scalar_ok
#print axioms JsProof.Test262.WithEval.Tests.scalar_bad
#print axioms JsProof.Test262.WithEval.Tests.method_ok
#print axioms JsProof.Test262.WithEval.Tests.method_newline
#print axioms JsProof.Test262.WithEval.Tests.not_callee
#print axioms JsProof.Test262.WithEval.Tests.value_not_error
#print axioms JsProof.Test262.WithEval.Tests.forbidden_mode
