import FlowClassStringFormFile
import FlowClassInspectThen
import Test262StringExpression

/-! The expression machine keeps its lexical bindings outside the user heap.
    Every method executes the ordinary conversion plan with the supplied
    operations. The range and form fragments leave the entire heap intact. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExpression.ExpressionFlow
open Objects
open Values (Text Datum)
open Strings.Composition (Env Term Range text lookup)
open Flow.Linear (effect sequence fetch insist expectTrue machine)
open Flow.Linear.Query (Reads)
variable {S : Type} {m : Flow.StringPlan.Methods S} {ops : Strings.Ops S}

abbrev Code (S A : Type) := Flow.Linear.Code (Env × Heap S) A

def invoke (m : Flow.StringPlan.Methods S) (ops : Strings.Ops S) (p : Strings.Plan) :
    Code S Datum :=
  (Flow.Linear.Cell.right.embed (Flow.StringPlan.compile m ops p)).bind fun out =>
    match out.result with
    | .normal d => .done d
    | _ => .blocked "abrupt string method"

theorem invoke_effect (ok : Flow.StringPlan.Models m ops) {p h d events}
    (ran : Strings.Executes ops h p ⟨.normal d,h,events⟩) (env : Env) :
    effect (invoke m ops p) (env,h) = some (d,(env,h)) := by
  have run := Flow.Linear.runs_iff.mp ((Flow.StringPlan.run_iff ok).mpr ⟨ran,rfl⟩)
  rw [invoke,sequence,Flow.Linear.Cell.embedded]
  dsimp only [Flow.Linear.Cell.right]
  rw [run]
  rfl

def sectionOf (m : Flow.StringPlan.Methods S) (ops : Strings.Ops S)
    (r : Range) (s : Text) : Code S Text :=
  (invoke m ops ((Strings.Position.span r.method).plan (text s) r.args)).bind fun d =>
    match d with
    | .text t => .done t
    | _ => .blocked "expected a string"

theorem section_effect (ok : Flow.StringPlan.Models m ops) (r : Range) {s}
    (valid : Text.Representable s) (env : Env) (h : Heap S) :
    effect (sectionOf m ops r s) (env,h) = some (r.read s,(env,h)) := by
  rw [sectionOf,sequence,invoke_effect ok (r.exec valid ops h)]
  rfl

def form (m : Flow.StringPlan.Methods S) (ops : Strings.Ops S)
    (f : Strings.Form) (s : Text) : Code S Datum :=
  invoke m ops (f.plan (text s) [])

theorem form_effect (ok : Flow.StringPlan.Models m ops) (f : Strings.Form) {s}
    (valid : Text.Representable s) (env : Env) (h : Heap S) :
    effect (form m ops f s) (env,h) = some (f.answer s,(env,h)) :=
  invoke_effect ok (Strings.Composition.form_exec f valid ops h) env

end JsProof.Test262.StringExpression.ExpressionFlow
