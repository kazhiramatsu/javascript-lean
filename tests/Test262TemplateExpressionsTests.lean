import Test262TemplateExpressions
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateExpressions.Tests


open GeneratorMeta (ascii)
def accepts (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def first := "var custom={toString:function(){return 'x';}};"

theorem nested_method :
    accepts (first ++ "assert.sameValue(`A${`B${custom}`}C`,'ABxC');") = true := by kernel_rfl

def throwing := "var obj={toString:function(){throw new Test262Error();}};"
def catches (s : String) := "assert.throws(Test262Error,function(){`" ++ s ++ "`;});"

theorem abrupt_conversion :
    accepts (throwing ++ catches "${obj}${fn()}") = true := by kernel_rfl

theorem abrupt_expression :
    accepts (catches "${function(){throw new Test262Error();}()}") = true := by kernel_rfl

theorem invalid_after_abrupt :
    accepts (throwing ++ catches "${obj}${`\\xZ0`}") = false := by kernel_rfl

theorem inherited :
    accepts "var plain={};assert.sameValue(`${plain}!`,'[object Object]!');" = true := by kernel_rfl

theorem member :
    accepts "var object={number:7};assert.sameValue(`${object['number']}`,'7');" = true := by kernel_rfl

theorem method :
    accepts "var object={fn:function(){return 'ok';}};assert.sameValue(`${object.fn()}`,'ok');" =
      true := by kernel_rfl

theorem callback_must_throw : accepts (first ++ catches "${custom}") = false := by kernel_rfl

theorem wrong_string :
    accepts (first ++ "assert.sameValue(`${custom}`,'[object Object]');") = false := by kernel_rfl

theorem bad_throw_newline :
    accepts (catches "${function(){throw\nnew Test262Error();}()}") = false := by kernel_rfl

theorem all_probes :
    accepts (first ++ "assert.sameValue(`${custom}`,'x');assert.sameValue(`${custom}`,'y');") =
      false := by kernel_rfl

theorem closed : accepts "var custom={};" = false := by kernel_rfl


end JsProof.Test262.TemplateExpressions.Tests

#print axioms JsProof.Test262.TemplateExpressions.Flow.Eval
#print axioms JsProof.Test262.TemplateExpressions.Flow.Rules
#print axioms JsProof.Test262.TemplateExpressions.Flow.cook
#print axioms JsProof.Test262.TemplateExpressions.Flow.valid_parts
#print axioms JsProof.Test262.TemplateExpressions.Flow.hole
#print axioms JsProof.Test262.TemplateExpressions.Flow.Hole
#print axioms JsProof.Test262.TemplateExpressions.Flow.hole_iff
#print axioms JsProof.Test262.TemplateExpressions.Flow.spans
#print axioms JsProof.Test262.TemplateExpressions.Flow.Steps
#print axioms JsProof.Test262.TemplateExpressions.Flow.steps_iff
#print axioms JsProof.Test262.TemplateExpressions.Flow.expression_throws
#print axioms JsProof.Test262.TemplateExpressions.Flow.conversion_throws
#print axioms JsProof.Test262.TemplateExpressions.Flow.evaluate
#print axioms JsProof.Test262.TemplateExpressions.Flow.Evaluates
#print axioms JsProof.Test262.TemplateExpressions.Flow.evaluate_iff
#print axioms JsProof.Test262.TemplateExpressions.Declaration
#print axioms JsProof.Test262.TemplateExpressions.remember
#print axioms JsProof.Test262.TemplateExpressions.declare
#print axioms JsProof.Test262.TemplateExpressions.setup
#print axioms JsProof.Test262.TemplateExpressions.Declared
#print axioms JsProof.Test262.TemplateExpressions.setup_iff
#print axioms JsProof.Test262.TemplateExpressions.Atom
#print axioms JsProof.Test262.TemplateExpressions.method
#print axioms JsProof.Test262.TemplateExpressions.read_field
#print axioms JsProof.Test262.TemplateExpressions.call_field
#print axioms JsProof.Test262.TemplateExpressions.atom
#print axioms JsProof.Test262.TemplateExpressions.AtomRun
#print axioms JsProof.Test262.TemplateExpressions.Expr
#print axioms JsProof.Test262.TemplateExpressions.textValue
#print axioms JsProof.Test262.TemplateExpressions.evaluate
#print axioms JsProof.Test262.TemplateExpressions.Evaluated
#print axioms JsProof.Test262.TemplateExpressions.evaluated
#print axioms JsProof.Test262.TemplateExpressions.render
#print axioms JsProof.Test262.TemplateExpressions.Rendered
#print axioms JsProof.Test262.TemplateExpressions.render_iff
#print axioms JsProof.Test262.TemplateExpressions.Probe
#print axioms JsProof.Test262.TemplateExpressions.Program
#print axioms JsProof.Test262.TemplateExpressions.matchesError
#print axioms JsProof.Test262.TemplateExpressions.matches_iff
#print axioms JsProof.Test262.TemplateExpressions.observe
#print axioms JsProof.Test262.TemplateExpressions.Observed
#print axioms JsProof.Test262.TemplateExpressions.observed_iff
#print axioms JsProof.Test262.TemplateExpressions.run
#print axioms JsProof.Test262.TemplateExpressions.Runs
#print axioms JsProof.Test262.TemplateExpressions.runs_iff
#print axioms JsProof.Test262.TemplateExpressions.execute
#print axioms JsProof.Test262.TemplateExpressions.check
#print axioms JsProof.Test262.TemplateExpressions.Effects
#print axioms JsProof.Test262.TemplateExpressions.check_iff
#print axioms JsProof.Test262.TemplateExpressions.lex
#print axioms JsProof.Test262.TemplateExpressions.Read.simple
#print axioms JsProof.Test262.TemplateExpressions.Read.body
#print axioms JsProof.Test262.TemplateExpressions.Read.fields
#print axioms JsProof.Test262.TemplateExpressions.Read.objectName
#print axioms JsProof.Test262.TemplateExpressions.Read.bindings
#print axioms JsProof.Test262.TemplateExpressions.Read.property
#print axioms JsProof.Test262.TemplateExpressions.Read.atom
#print axioms JsProof.Test262.TemplateExpressions.Read.text
#print axioms JsProof.Test262.TemplateExpressions.Read.text_sound
#print axioms JsProof.Test262.TemplateExpressions.Read.expr
#print axioms JsProof.Test262.TemplateExpressions.Read.probe
#print axioms JsProof.Test262.TemplateExpressions.Read.script
#print axioms JsProof.Test262.TemplateExpressions.parse
#print axioms JsProof.Test262.TemplateExpressions.parse_iff
#print axioms JsProof.Test262.TemplateExpressions.Pass
#print axioms JsProof.Test262.TemplateExpressions.pass_both
#print axioms JsProof.Test262.TemplateExpressions.replay
#print axioms JsProof.Test262.TemplateExpressions.Pass.source
#print axioms JsProof.Test262.TemplateExpressions.Tests.nested_method
#print axioms JsProof.Test262.TemplateExpressions.Tests.abrupt_conversion
#print axioms JsProof.Test262.TemplateExpressions.Tests.abrupt_expression
#print axioms JsProof.Test262.TemplateExpressions.Tests.invalid_after_abrupt
#print axioms JsProof.Test262.TemplateExpressions.Tests.inherited
#print axioms JsProof.Test262.TemplateExpressions.Tests.member
#print axioms JsProof.Test262.TemplateExpressions.Tests.method
#print axioms JsProof.Test262.TemplateExpressions.Tests.callback_must_throw
#print axioms JsProof.Test262.TemplateExpressions.Tests.wrong_string
#print axioms JsProof.Test262.TemplateExpressions.Tests.bad_throw_newline
#print axioms JsProof.Test262.TemplateExpressions.Tests.all_probes
#print axioms JsProof.Test262.TemplateExpressions.Tests.closed
