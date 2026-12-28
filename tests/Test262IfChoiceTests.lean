import Test262IfChoiceEval
import Test262IfChoice
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.IfChoice.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def dynamic (src : String) : Bool :=
  match lex src with
  | .ok ts => match IfChoiceEval.parse ts with
    | some task => IfChoiceEval.check task
    | none => false
  | .error _ => false

example : accepted "var c=1; if(true) if(false) c=6; else c++; if(c!=2) throw new Test262Error('bad');" = true := by kernel_rfl
example : accepted "try{if((function(){throw 'ok'})()){throw new Test262Error('bad');}}catch(e){if(e!=='ok')throw new Test262Error('e');}" = true := by kernel_rfl

example : accepted "if(!(new Boolean(false))) throw new Test262Error('x');" = true := by kernel_rfl
example : accepted "if(!(new Number(NaN))) throw new Test262Error('x');" = true := by kernel_rfl
example : accepted "if(function __func(){throw 7;}) {;} else throw new Test262Error('x');" = true := by kernel_rfl
example : accepted "if(function __func(){throw 7;}()) {;} else throw new Test262Error('x');" = false := by kernel_rfl
example : accepted "if(false) if(true); else throw new Test262Error('x');" = true := by kernel_rfl
example : accepted "if(true) if(false); else throw new Test262Error('x');" = false := by kernel_rfl
example : accepted "try{if(true)throw new Test262Error('x');}catch(e){;}" = false := by kernel_rfl
example : accepted "if(true) {;" = false := by kernel_rfl
example : accepted "if(true) ; }" = false := by kernel_rfl
example : accepted "if(true) c++;" = false := by kernel_rfl
example : accepted "if(true) ; else" = false := by kernel_rfl
example : accepted "if(e!==0) ;" = false := by kernel_rfl
example : accepted "if(false) throw\nnew Test262Error('x');" = false := by kernel_rfl
example : accepted "if(eval('true')){}else{throw new Test262Error('x');}" = false := by kernel_rfl
example : dynamic "if(eval('true')){}else{throw new Test262Error('ok');}" = true := by kernel_rfl
example : dynamic "if(eval('false')){}else{throw new Test262Error('x');}" = false := by kernel_rfl
example : dynamic "if(eval('true;bad()')){}else{throw new Test262Error('x');}" = false := by kernel_rfl
example : dynamic "if(eval('true')){}else{throw new Test262Error('x');};" = false := by kernel_rfl

end JsProof.Test262.IfChoice.Tests

#print axioms JsProof.Test262.TryFlow.Test
#print axioms JsProof.Test262.TryFlow.condition
#print axioms JsProof.Test262.TryFlow.Conditional
#print axioms JsProof.Test262.TryFlow.condition_iff
#print axioms JsProof.Test262.TryFlow.Conditional.unique
#print axioms JsProof.Test262.TryFlow.condition_failed
#print axioms JsProof.Test262.TryFlow.no_else
#print axioms JsProof.Test262.TryFlow.selected_empty
#print axioms JsProof.Test262.TryFlow.short_left
#print axioms JsProof.Test262.IfChoice.V
#print axioms JsProof.Test262.IfChoice.Wrapper
#print axioms JsProof.Test262.IfChoice.Wrapper.convert
#print axioms JsProof.Test262.IfChoice.box
#print axioms JsProof.Test262.IfChoice.fresh_truth
#print axioms JsProof.Test262.IfChoice.Body
#print axioms JsProof.Test262.IfChoice.Body.result
#print axioms JsProof.Test262.IfChoice.function
#print axioms JsProof.Test262.IfChoice.no_global
#print axioms JsProof.Test262.IfChoice.inner
#print axioms JsProof.Test262.IfChoice.inner_scanned
#print axioms JsProof.Test262.IfChoice.Store
#print axioms JsProof.Test262.IfChoice.Expr
#print axioms JsProof.Test262.IfChoice.Scope
#print axioms JsProof.Test262.IfChoice.Action
#print axioms JsProof.Test262.IfChoice.Outcome
#print axioms JsProof.Test262.IfChoice.Expr.eval
#print axioms JsProof.Test262.IfChoice.truthy_box
#print axioms JsProof.Test262.IfChoice.closure_not_called
#print axioms JsProof.Test262.IfChoice.throws
#print axioms JsProof.Test262.IfChoice.Expr.safe
#print axioms JsProof.Test262.IfChoice.asStatement
#print axioms JsProof.Test262.IfChoice.fault
#print axioms JsProof.Test262.IfChoice.Leaf
#print axioms JsProof.Test262.IfChoice.Leaf.act
#print axioms JsProof.Test262.IfChoice.incremented
#print axioms JsProof.Test262.IfChoice.Code
#print axioms JsProof.Test262.IfChoice.sequence
#print axioms JsProof.Test262.IfChoice.enter
#print axioms JsProof.Test262.IfChoice.branch
#print axioms JsProof.Test262.IfChoice.catcher
#print axioms JsProof.Test262.IfChoice.attempt
#print axioms JsProof.Test262.IfChoice.Stmt
#print axioms JsProof.Test262.IfChoice.compile
#print axioms JsProof.Test262.IfChoice.branch_iff
#print axioms JsProof.Test262.IfChoice.attempt_iff
#print axioms JsProof.Test262.IfChoice.test_aborts
#print axioms JsProof.Test262.IfChoice.try_condition
#print axioms JsProof.Test262.IfChoice.skip
#print axioms JsProof.Test262.IfChoice.Safe
#print axioms JsProof.Test262.IfChoice.leaf_safe
#print axioms JsProof.Test262.IfChoice.sequence_safe
#print axioms JsProof.Test262.IfChoice.branch_safe
#print axioms JsProof.Test262.IfChoice.attempt_safe
#print axioms JsProof.Test262.IfChoice.safe
#print axioms JsProof.Test262.IfChoice.Implements
#print axioms JsProof.Test262.IfChoice.implements
#print axioms JsProof.Test262.IfChoice.Implements.unique
#print axioms JsProof.Test262.IfChoice.failed_prefix
#print axioms JsProof.Test262.IfChoice.Program
#print axioms JsProof.Test262.IfChoice.check
#print axioms JsProof.Test262.IfChoice.Observed
#print axioms JsProof.Test262.IfChoice.check_iff
#print axioms JsProof.Test262.IfChoice.lex
#print axioms JsProof.Test262.IfChoice.body
#print axioms JsProof.Test262.IfChoice.functionExpr
#print axioms JsProof.Test262.IfChoice.wrapper
#print axioms JsProof.Test262.IfChoice.atom
#print axioms JsProof.Test262.IfChoice.test
#print axioms JsProof.Test262.IfChoice.failure
#print axioms JsProof.Test262.IfChoice.leaf
#print axioms JsProof.Test262.IfChoice.series
#print axioms JsProof.Test262.IfChoice.single
#print axioms JsProof.Test262.IfChoice.parse
#print axioms JsProof.Test262.IfChoice.Pass
#print axioms JsProof.Test262.IfChoice.pass_both
#print axioms JsProof.Test262.IfChoice.replay
#print axioms JsProof.Test262.IfChoiceEval.Program
#print axioms JsProof.Test262.IfChoiceEval.lex
#print axioms JsProof.Test262.IfChoiceEval.parse
#print axioms JsProof.Test262.IfChoiceEval.stmt
#print axioms JsProof.Test262.IfChoiceEval.check
#print axioms JsProof.Test262.IfChoiceEval.Observed
#print axioms JsProof.Test262.IfChoiceEval.check_iff
#print axioms JsProof.Test262.IfChoiceEval.once
#print axioms JsProof.Test262.IfChoiceEval.Pass
#print axioms JsProof.Test262.IfChoiceEval.pass_both
#print axioms JsProof.Test262.IfChoiceEval.replay
