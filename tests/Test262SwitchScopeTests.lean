import Test262SwitchScope
import Test262SwitchScopeEval
import Test262SwitchScopeGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.SwitchScope.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def dynamic (src : String) : Bool :=
  match SwitchScopeEval.lex src with
  | .ok ts => match SwitchScopeEval.parse ts with
    | some task => SwitchScopeEval.check task
    | none => false
  | .error _ => false

def capture (name : String) := name ++ "=function(){return x;}"

def lexical (want : String) :=
  "let x=7;var probeExpr,probeSelector;switch(" ++ capture "probeExpr" ++ ",3){" ++
  "case " ++ capture "probeSelector" ++ ",3:let x=9;}" ++
  "assert.sameValue(probeExpr(),7);assert.sameValue(probeSelector()," ++ want ++ ");"

def evaluated (code : String) :=
  "var probeExpr;var " ++ capture "probeBefore" ++ ";switch(eval('" ++ code ++ "')," ++
  capture "probeExpr" ++ "){default:var x=11;}" ++
  "assert.sameValue(probeBefore(),11);assert.sameValue(probeExpr(),11);"

example : accepted (lexical "9") = true := by kernel_rfl
example : dynamic (evaluated "var x=4;") = true := by kernel_rfl

example : accepted (lexical "7") = false := by kernel_rfl
example : dynamic (lexical "9") = false := by kernel_rfl
example : accepted (evaluated "var x=4;") = false := by kernel_rfl
example : dynamic (evaluated "var y=4;") = false := by kernel_rfl
example : dynamic (evaluated "var x=4;alert(1);") = false := by kernel_rfl
example : dynamic (evaluated "let x=4;") = false := by kernel_rfl

def switchWith (a b : String) :=
  "let x=5;var probe1;switch(null){case 0:" ++ a ++ "default:" ++ capture "probe1" ++ ";" ++
  b ++ "}assert.sameValue(probe1(),5);"

example : accepted (switchWith "" "let x=5;") = true := by kernel_rfl
-- A skipped lexical declaration leaves a TDZ. The global of the same
-- name cannot substitute for the local value.
example : accepted (switchWith "let x=5;" "") = false := by kernel_rfl
example : accepted (switchWith "let x=5;" "let x=5;") = false := by kernel_rfl
example : accepted (switchWith "var x=5;" "let x=5;") = false := by kernel_rfl
example : accepted "switch(true){case false:var f;default:var f;}" = true := by kernel_rfl
example : accepted "switch(true){case true:var f=1;default:var f;}" = false := by kernel_rfl
example : accepted "switch(true){default:var f;default:var f;}" = false := by kernel_rfl

end JsProof.Test262.SwitchScope.Tests

#print axioms JsProof.Test262.SwitchScope.Site
#print axioms JsProof.Test262.SwitchScope.Addr
#print axioms JsProof.Test262.SwitchScope.Env
#print axioms JsProof.Test262.SwitchScope.root
#print axioms JsProof.Test262.SwitchScope.Site.chain
#print axioms JsProof.Test262.SwitchScope.Site.interval
#print axioms JsProof.Test262.SwitchScope.lookup
#print axioms JsProof.Test262.SwitchScope.Store
#print axioms JsProof.Test262.SwitchScope.Store.fetch
#print axioms JsProof.Test262.SwitchScope.Store.openBlock
#print axioms JsProof.Test262.SwitchScope.Store.write
#print axioms JsProof.Test262.SwitchScope.Store.initialize
#print axioms JsProof.Test262.SwitchScope.Store.capture
#print axioms JsProof.Test262.SwitchScope.Store.call
#print axioms JsProof.Test262.SwitchScope.address
#print axioms JsProof.Test262.SwitchScope.tdz
#print axioms JsProof.Test262.SwitchScope.later
#print axioms JsProof.Test262.SwitchScope.outer_same
#print axioms JsProof.Test262.SwitchScope.distinct
#print axioms JsProof.Test262.SwitchScope.direct
#print axioms JsProof.Test262.SwitchScope.performed
#print axioms JsProof.Test262.SwitchScope.V
#print axioms JsProof.Test262.SwitchScope.Expr
#print axioms JsProof.Test262.SwitchScope.before
#print axioms JsProof.Test262.SwitchScope.Expr.eval
#print axioms JsProof.Test262.SwitchScope.Expr.eval_before
#print axioms JsProof.Test262.SwitchScope.selector
#print axioms JsProof.Test262.SwitchScope.Stmt
#print axioms JsProof.Test262.SwitchScope.Stmt.eval
#print axioms JsProof.Test262.SwitchScope.sequence
#print axioms JsProof.Test262.SwitchScope.body
#print axioms JsProof.Test262.SwitchScope.Clause
#print axioms JsProof.Test262.SwitchScope.Block
#print axioms JsProof.Test262.SwitchScope.Block.evaluate
#print axioms JsProof.Test262.SwitchScope.Executed
#print axioms JsProof.Test262.SwitchScope.evaluate_iff
#print axioms JsProof.Test262.SwitchScope.order
#print axioms JsProof.Test262.SwitchScope.Fresh
#print axioms JsProof.Test262.SwitchScope.Frame
#print axioms JsProof.Test262.SwitchScope.Frame.refl
#print axioms JsProof.Test262.SwitchScope.Frame.trans
#print axioms JsProof.Test262.SwitchScope.Expr.frame
#print axioms JsProof.Test262.SwitchScope.selector_frame
#print axioms JsProof.Test262.SwitchScope.selected_frame
#print axioms JsProof.Test262.SwitchScope.active
#print axioms JsProof.Test262.SwitchScope.stmt_frame
#print axioms JsProof.Test262.SwitchScope.sequence_frame
#print axioms JsProof.Test262.SwitchScope.fall_frame
#print axioms JsProof.Test262.SwitchScope.case_frame
#print axioms JsProof.Test262.SwitchScope.Executed.lexical
#print axioms JsProof.Test262.SwitchScope.Executed.nonlexical
#print axioms JsProof.Test262.SwitchScope.Executed.fresh
#print axioms JsProof.Test262.SwitchScope.Assertion
#print axioms JsProof.Test262.SwitchScope.actual
#print axioms JsProof.Test262.SwitchScope.Store.logged
#print axioms JsProof.Test262.SwitchScope.Action
#print axioms JsProof.Test262.SwitchScope.Action.step
#print axioms JsProof.Test262.SwitchScope.Step
#print axioms JsProof.Test262.SwitchScope.step_iff
#print axioms JsProof.Test262.SwitchScope.run
#print axioms JsProof.Test262.SwitchScope.Trace
#print axioms JsProof.Test262.SwitchScope.run_iff
#print axioms JsProof.Test262.SwitchScope.Step.valid
#print axioms JsProof.Test262.SwitchScope.Trace.valid
#print axioms JsProof.Test262.SwitchScope.Mode
#print axioms JsProof.Test262.SwitchScope.Mode.evalEnabled
#print axioms JsProof.Test262.SwitchScope.Mode.start
#print axioms JsProof.Test262.SwitchScope.Mode.valid
#print axioms JsProof.Test262.SwitchScope.Program
#print axioms JsProof.Test262.SwitchScope.checkedProbe
#print axioms JsProof.Test262.SwitchScope.complete
#print axioms JsProof.Test262.SwitchScope.check
#print axioms JsProof.Test262.SwitchScope.Observed
#print axioms JsProof.Test262.SwitchScope.check_iff
#print axioms JsProof.Test262.SwitchScope.Reader
#print axioms JsProof.Test262.SwitchScope.lex
#print axioms JsProof.Test262.SwitchScope.Header
#print axioms JsProof.Test262.SwitchScope.name
#print axioms JsProof.Test262.SwitchScope.destinations
#print axioms JsProof.Test262.SwitchScope.closure
#print axioms JsProof.Test262.SwitchScope.header
#print axioms JsProof.Test262.SwitchScope.save
#print axioms JsProof.Test262.SwitchScope.code
#print axioms JsProof.Test262.SwitchScope.expr
#print axioms JsProof.Test262.SwitchScope.statement
#print axioms JsProof.Test262.SwitchScope.statements
#print axioms JsProof.Test262.SwitchScope.clauses
#print axioms JsProof.Test262.SwitchScope.declarations
#print axioms JsProof.Test262.SwitchScope.count
#print axioms JsProof.Test262.SwitchScope.block
#print axioms JsProof.Test262.SwitchScope.assertion
#print axioms JsProof.Test262.SwitchScope.observations
#print axioms JsProof.Test262.SwitchScope.read
#print axioms JsProof.Test262.SwitchScope.enabled
#print axioms JsProof.Test262.SwitchScope.parseWith
#print axioms JsProof.Test262.SwitchScope.parse
#print axioms JsProof.Test262.SwitchScope.profile
#print axioms JsProof.Test262.SwitchScope.globalObject
#print axioms JsProof.Test262.SwitchScope.declaration_only
#print axioms JsProof.Test262.SwitchScope.bare_defined
#print axioms JsProof.Test262.SwitchScope.object_lexical
#print axioms JsProof.Test262.SwitchScope.object_var
#print axioms JsProof.Test262.SwitchScope.clash
#print axioms JsProof.Test262.SwitchScope.Accurate
#print axioms JsProof.Test262.SwitchScope.direct_ok
#print axioms JsProof.Test262.SwitchScope.Expr.accurate
#print axioms JsProof.Test262.SwitchScope.selector_ok
#print axioms JsProof.Test262.SwitchScope.selected_ok
#print axioms JsProof.Test262.SwitchScope.sequence_evals
#print axioms JsProof.Test262.SwitchScope.fall_evals
#print axioms JsProof.Test262.SwitchScope.Executed.accurate
#print axioms JsProof.Test262.SwitchScope.Trace.accurate
#print axioms JsProof.Test262.SwitchScope.Mode.start_accurate
#print axioms JsProof.Test262.SwitchScope.initial_eval
#print axioms JsProof.Test262.SwitchScope.Pass
#print axioms JsProof.Test262.SwitchScope.pass_both
#print axioms JsProof.Test262.SwitchScope.replay
#print axioms JsProof.Test262.SwitchScopeEval.lex
#print axioms JsProof.Test262.SwitchScopeEval.Program
#print axioms JsProof.Test262.SwitchScopeEval.parse
#print axioms JsProof.Test262.SwitchScopeEval.check
#print axioms JsProof.Test262.SwitchScopeEval.Observed
#print axioms JsProof.Test262.SwitchScopeEval.check_iff
#print axioms JsProof.Test262.SwitchScopeEval.Pass
#print axioms JsProof.Test262.SwitchScopeEval.pass_sloppy
#print axioms JsProof.Test262.SwitchScopeEval.replay
#print axioms JsProof.Test262.SwitchScopeEval.no_strict
#print axioms JsProof.Test262.SwitchScopeEval.inner
