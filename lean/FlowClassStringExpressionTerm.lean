import FlowClassStringExpressionRange

/-! Evaluate two primitive string operands before testing the maximum
    length. A range evaluation consumes the actual value of its receiver. -/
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

def checked (s : Text) : Code S Text :=
  insist (Strings.allowed s) (.done s)

def value (m : Flow.StringPlan.Methods S) (ops : Strings.Ops S) : Term → Code S Text
  | .literal s => checked s
  | .localText name => .read fun w => fetch (Strings.Composition.lookup w.1 name) checked
  | .plus l r => (value m ops l).bind fun a =>
    (value m ops r).bind fun b =>
      insist (decide (a.length + b.length ≤ 9007199254740991)) (.done (a ++ b))
  | .part x r => (value m ops x).bind (sectionOf m ops r)

theorem value_effect (ok : Flow.StringPlan.Models m ops) (x : Term) (env : Env) (h : Heap S) :
    Reads (env,h) (value m ops x) (x.eval env) := by
  induction x with
  | literal s =>
    rw [value,Term.eval,checked]
    cases Strings.allowed s <;> rfl
  | localText name =>
    rw [value,Term.eval]
    unfold Reads
    rw [effect]
    apply Reads.fetch
    intro s
    rw [checked]
    cases Strings.allowed s <;> rfl
  | plus l r left right =>
    rw [value,Term.eval]
    apply left.bind
    intro a
    apply right.bind
    intro b
    by_cases size : a.length + b.length ≤ 9007199254740991
    · rw [decide_eq_true size,ite_eq_left size]
      rfl
    rw [decide_eq_false size,ite_eq_right size]
    rfl
  | part x r ih =>
    unfold Reads at ih ⊢
    rw [value,Term.eval,sequence,ih]
    cases step : x.eval env with
    | none => rfl
    | some s =>
      exact section_effect ok r (Strings.Composition.evaluates_iff.mp step).representable env h

theorem value_iff (ok : Flow.StringPlan.Models m ops) {x env h s t} :
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (value m ops x) (env,h)) (Flow.VM.start (.done s) t) ↔
      Strings.Composition.Evaluates env x s ∧ t = (env,h) := by
  rw [(value_effect ok x env h).trace,Strings.Composition.evaluates_iff]

def expectedValue (m : Flow.StringPlan.Methods S) (ops : Strings.Ops S) : Expected → Code S Datum
  | .value b => .done (.flag b)
  | .string x => (value m ops x).bind fun s => .done (.text s)

theorem expected_effect (ok : Flow.StringPlan.Models m ops) (x : Expected) (env h) :
    Reads (env,h) (expectedValue m ops x) (x.eval env) := by
  cases x with
  | value => rfl
  | string x =>
    have step := value_effect ok x env h
    unfold Reads at step ⊢
    rw [expectedValue,Expected.eval,sequence,step]
    cases x.eval env <;> rfl

end JsProof.Test262.StringExpression.ExpressionFlow
