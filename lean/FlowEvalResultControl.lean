import FlowEvalResultBinding
import FlowLinearIsolate

/-!
The nested grammar has seven closed control forms. In particular the
body of do runs before its failed test. The other two loops do not
enter the body. The event log and statement completion agree with
the budget-one, two-round evaluator, before PerformEval fills empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalResultComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Slot State Control Site)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {strings caller strict del : Bool} {x : Slot}
  {v w : V} {c : EvalResult.Completion}


abbrev Step := Code Completions.State Completions.Completion

def blank : Step := .done Completions.empty

def testFalse (branch : Bool) : Code Completions.State Bool :=
  (.done (.bool false) : Code Completions.State Completions.Scalar).bind fun lit =>
    let flag := lit.test
    .read fun s => .write (s.emit (if branch then .choose flag else .test flag)) (.done flag)

def loop : Step :=
  (testFalse false).bind fun more =>
    if more then .blocked "expected a false condition" else .done Completions.undefined

def control : Control → Step
  | .blank | .block => blank
  | .choose => (testFalse true).bind fun flag =>
    (if flag then blank else blank).bind fun completion => .done completion.withUndefined
  | .loop | .forLoop => loop
  | .once => blank.bind fun _ => loop
  | .switch => (.done (Completions.Scalar.num 1) : Code Completions.State _).bind fun _ =>
    .done Completions.undefined

theorem control_eq (p : Control) (s : Completions.State) :
    effect (control p) s = some (p.annotated,{s with log := s.log ++ p.events}) := by
  cases p <;> simp only [Control.events,List.append_nil] <;> rfl

theorem control_iff {p : Control} {s t : Completions.State} {c : Completions.Completion} :
    Trace (control p) s c t ↔ Completions.Flow.evaluate 1 2 p.statement s = some (c,t) := by
  rw [Trace,trace_iff,control_eq,EvalResult.flow]

def flow (p : Control) : Code State EvalResult.Completion :=
  (isolate {} (control p)).bind fun answer =>
    .done (EvalResult.normalValue answer.1)

theorem flow_eq (p : Control) (s : State) : effect (flow p) s = some (p.raw,s) := by
  rw [flow,sequence,isolate_eq,control_eq]
  dsimp only [Option.map,Bind.bind,Option.bind,effect]
  rw [(EvalResult.projected p).1]

end JsProof.Test262.EvalResultComposition
