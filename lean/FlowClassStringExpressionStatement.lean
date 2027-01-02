import FlowClassStringExpressionTerm

/-! The assertion evaluates its goal after the call. A declaration adds
    just one binding. Captures and method checks leave the environment intact. -/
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

def command (m : Flow.StringPlan.Methods S) (ops : Strings.Ops S) : Statement → Code S Unit
  | .localText name x => (value m ops x).bind fun a => .read fun w =>
    .write ((name,a) :: w.1,w.2) (.done ())
  | .capture _ name => fetch (StringForm.library.method name) fun _ => .done ()
  | .kind name target => fetch (StringForm.library.method name) fun _ =>
    expectTrue (decide (target = Assignments.ascii "function"))
  | .same name x want => (value m ops x).bind fun s =>
    fetch (StringForm.library.method name) fun f =>
      (form m ops f s).bind fun got =>
        (expectedValue m ops want).bind fun d => expectTrue (Harness.same got d)

theorem command_effect (ok : Flow.StringPlan.Models m ops) (st : Statement) (env h) :
    effect (command m ops st) (env,h) =
      (StringExpression.apply env st).map (fun t => ((),t,h)) := by
  cases st with
  | localText name x =>
    have read := value_effect ok x env h
    unfold Reads at read
    rw [command,StringExpression.apply,sequence,read]
    cases x.eval env <;> rfl
  | capture alias name =>
    rw [command,StringExpression.apply]
    cases StringForm.library.method name <;> rfl
  | kind name target =>
    rw [command,StringExpression.apply]
    cases StringForm.library.method name
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some,fetch]
    by_cases hit : target = Assignments.ascii "function"
    · rw [decide_eq_true hit,ite_eq_left hit]
      rfl
    rw [decide_eq_false hit,ite_eq_right hit]
    rfl
  | same name x want =>
    have read := value_effect ok x env h
    have goal := expected_effect ok want env h
    unfold Reads at read goal
    rw [command,StringExpression.apply,sequence,read]
    cases eq : x.eval env with
    | none => rfl
    | some s =>
      cases StringForm.library.method name with
      | none => rfl
      | some f =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,fetch]
        rw [sequence,form_effect ok f (Strings.Composition.evaluates_iff.mp eq).representable]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,goal]
        cases want.eval env with
        | none => rfl
        | some d =>
          dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
          cases Harness.same (f.answer s) d <;> rfl

theorem apply_iff {env st next} :
    StringExpression.apply env st = some next ↔ Applied env st next := by
  refine ⟨applied,?_⟩
  intro evidence
  cases evidence with
  | localText read =>
    rw [StringExpression.apply,Strings.Composition.evaluates_iff.mpr read]
    rfl
  | capture method => rw [StringExpression.apply,method]; rfl
  | kind method =>
    rw [StringExpression.apply,method]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left rfl]
    rfl
  | @same x s name f d want read method called expected =>
    have found : want.eval env = some d := by
      cases expected with
      | value => rfl
      | string evaluated =>
        rw [Expected.eval,Strings.Composition.evaluates_iff.mpr evaluated]
        rfl
    rw [StringExpression.apply,Strings.Composition.evaluates_iff.mpr read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [method]
    dsimp only [Option.bind_some]
    rw [found]
    dsimp only [Option.bind_some]
    rw [ite_eq_left ((Harness.same_iff _ _).mpr (Strings.Form.answer_iff.mpr called.1))]
    rfl

end JsProof.Test262.StringExpression.ExpressionFlow
