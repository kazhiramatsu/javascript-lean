import Test262DynamicEval
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicEval.Tests

private def files (source dep : String) : List Modules.File :=
  [⟨"./outer.js",source⟩,⟨"./d.js",dep⟩]
private def dep := "export var x=8;export {x as y} from './d.js';"
private def expr := "import('./d.js');"
private def checks := "assert.sameValue(Promise.resolve(q),q);assert.sameValue(Object.getPrototypeOf(q),Promise.prototype);"
private def handler := "q.then(m=>{assert.sameValue(m.x,8);assert.sameValue(m.y,8,'live');}).then($DONE,$DONE);"
private def text (s : String) := "const q=eval(\"" ++ s ++ "\");" ++ checks ++ handler

theorem direct : ∀ strict, Pass strict (files (text expr) dep) := sound (by kernel_rfl)

theorem extra_inner : check (files (text (expr ++ "0;")) dep) = false := by kernel_rfl

theorem comment_boundary :
    check (files (text ("/*" ++ expr ++ "*/")) dep) = false := by kernel_rfl

theorem broken_string :
    check (files (text "import('./d.js);") dep) = false := by kernel_rfl

theorem direct_only :
    check (files ("const q=(0,eval)(\"" ++ expr ++ "\");" ++ checks ++ handler) dep) = false :=
  by kernel_rfl

theorem captured :
    check (files ("const eval=eval(\"" ++ expr ++ "\");" ++ checks ++ handler) dep) = false :=
  by kernel_rfl

theorem wrong_graph :
    check (files (text "import('./other.js');") dep) = false := by kernel_rfl

theorem no_semicolon :
    check (files (text "import('./d.js')") dep) = false := by kernel_rfl

theorem changed_value :
    check (files (text expr) "export var x=8;export var y=0;") = false := by kernel_rfl

theorem ignored_inner_import :
    check (files (text (expr ++ expr)) dep) = false := by kernel_rfl

theorem double_done :
    check (files (text expr ++ "$DONE();") dep) = false := by kernel_rfl

theorem missing_observations :
    check (files ("const q=eval(\"" ++ expr ++ "\");" ++ checks ++ "q.then(m=>{}).then($DONE,$DONE);")
      dep) = false := by kernel_rfl

theorem eval_cannot_run_alone (active : Context) (path : Values.Text) :
    execute [active] {} path = none := rfl

theorem string_outside_ascii : decode [0xd800] = none := by kernel_rfl

end JsProof.Test262.DynamicEval.Tests

#print axioms JsProof.Test262.DynamicHandledThen.attach
#print axioms JsProof.Test262.DynamicHandledThen.ready
#print axioms JsProof.Test262.DynamicHandledThen.Report
#print axioms JsProof.Test262.DynamicHandledThen.receive
#print axioms JsProof.Test262.DynamicHandledThen.notify
#print axioms JsProof.Test262.DynamicHandledThen.drive
#print axioms JsProof.Test262.DynamicHandledThen.Observed
#print axioms JsProof.Test262.DynamicHandledThen.run
#print axioms JsProof.Test262.DynamicHandledThen.failed
#print axioms JsProof.Test262.DynamicEval.decode
#print axioms JsProof.Test262.DynamicEval.scan
#print axioms JsProof.Test262.DynamicEval.body
#print axioms JsProof.Test262.DynamicEval.Code
#print axioms JsProof.Test262.DynamicEval.read
#print axioms JsProof.Test262.DynamicEval.Context
#print axioms JsProof.Test262.DynamicEval.push
#print axioms JsProof.Test262.DynamicEval.inherited
#print axioms JsProof.Test262.DynamicEval.Returned
#print axioms JsProof.Test262.DynamicEval.execute
#print axioms JsProof.Test262.DynamicEval.perform
#print axioms JsProof.Test262.DynamicEval.Evaluated
#print axioms JsProof.Test262.DynamicEval.response
#print axioms JsProof.Test262.DynamicEval.resumed
#print axioms JsProof.Test262.DynamicEval.iff_result
#print axioms JsProof.Test262.DynamicEval.Verdict
#print axioms JsProof.Test262.DynamicEval.satisfies
#print axioms JsProof.Test262.DynamicEval.compare
#print axioms JsProof.Test262.DynamicEval.compare_iff
#print axioms JsProof.Test262.DynamicEval.observe
#print axioms JsProof.Test262.DynamicEval.wrong
#print axioms JsProof.Test262.DynamicEval.All
#print axioms JsProof.Test262.DynamicEval.every
#print axioms JsProof.Test262.DynamicEval.succeeds
#print axioms JsProof.Test262.DynamicEval.success_iff
#print axioms JsProof.Test262.DynamicEval.binding
#print axioms JsProof.Test262.DynamicEval.handler
#print axioms JsProof.Test262.DynamicEval.assertion
#print axioms JsProof.Test262.DynamicEval.rest
#print axioms JsProof.Test262.DynamicEval.Body
#print axioms JsProof.Test262.DynamicEval.read_rest
#print axioms JsProof.Test262.DynamicEval.Program
#print axioms JsProof.Test262.DynamicEval.parse
#print axioms JsProof.Test262.DynamicEval.script
#print axioms JsProof.Test262.DynamicEval.Caller
#print axioms JsProof.Test262.DynamicEval.both
#print axioms JsProof.Test262.DynamicEval.Trial
#print axioms JsProof.Test262.DynamicEval.evaluate
#print axioms JsProof.Test262.DynamicEval.outer
#print axioms JsProof.Test262.DynamicEval.client
#print axioms JsProof.Test262.DynamicEval.Graph
#print axioms JsProof.Test262.DynamicEval.graph
#print axioms JsProof.Test262.DynamicEval.Graph.run
#print axioms JsProof.Test262.DynamicEval.Graph.wrong
#print axioms JsProof.Test262.DynamicEval.check
#print axioms JsProof.Test262.DynamicEval.Completed
#print axioms JsProof.Test262.DynamicEval.Pass
#print axioms JsProof.Test262.DynamicEval.sound
#print axioms JsProof.Test262.DynamicEval.Completed.clean
#print axioms JsProof.Test262.DynamicEval.Tests.direct
#print axioms JsProof.Test262.DynamicEval.Tests.extra_inner
#print axioms JsProof.Test262.DynamicEval.Tests.comment_boundary
#print axioms JsProof.Test262.DynamicEval.Tests.broken_string
#print axioms JsProof.Test262.DynamicEval.Tests.direct_only
#print axioms JsProof.Test262.DynamicEval.Tests.captured
#print axioms JsProof.Test262.DynamicEval.Tests.wrong_graph
#print axioms JsProof.Test262.DynamicEval.Tests.no_semicolon
#print axioms JsProof.Test262.DynamicEval.Tests.changed_value
#print axioms JsProof.Test262.DynamicEval.Tests.ignored_inner_import
#print axioms JsProof.Test262.DynamicEval.Tests.double_done
#print axioms JsProof.Test262.DynamicEval.Tests.missing_observations
#print axioms JsProof.Test262.DynamicEval.Tests.eval_cannot_run_alone
#print axioms JsProof.Test262.DynamicEval.Tests.string_outside_ascii
