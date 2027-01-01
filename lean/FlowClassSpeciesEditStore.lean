import FlowClassSpeciesCommand
import FlowClassEditHooks
import Test262SpeciesEdit
import FlowLinearIsolate

/-! Run the existing edit program on the projected node table. Commit
    its node changes even on failure, retaining the species realm's log. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesEdits.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SpeciesScripts.SpeciesFlow (Code ResultCode)

abbrev ChangeCode := ObjectId → EditScripts.EditFlow.ResultCode Unit

def mutate (i : ObjectId) (op : ChangeCode) : ResultCode Unit :=
  (SpeciesScripts.SpeciesFlow.resolve i).bind fun
  | none => .done .typeError
  | some base => .read fun h =>
    (Flow.Linear.isolate (project h) (op base)).bind fun out =>
      .action (fun s => restore s out) "unsupported mutation result"

theorem mutate_effect {op : ChangeCode} {f : Change}
    (implemented : ∀ id h, effect (op id) h = f h id) (i h) :
    effect (mutate i op) h = SpeciesEdits.mutate h i f := by
  rw [mutate,SpeciesEdits.mutate]
  apply (SpeciesScripts.SpeciesFlow.resolved i h).then_do
  intro target
  cases target with
  | none => rfl
  | some base =>
    rw [effect,sequence,Flow.Linear.isolate_eq,implemented]
    dsimp only
    cases f (project h) base with
    | none => rfl
    | some pair => exact Flow.Linear.action (fun s => restore s pair) "unsupported mutation result" h

theorem retained {op : ChangeCode} {f : Change}
    (implemented : ∀ id h, effect (op id) h = f h id)
    {h i j u} (alive : SpeciesScripts.resolve h i = some (some j))
    (rejected : Runs machine (op j) (project h) .typeError u) :
    Runs machine (mutate i op) h .typeError {h with nodes := u.nodes} := by
  rw [Flow.Linear.runs_iff,mutate_effect implemented]
  apply retains_failure alive
  rw [← implemented]
  exact Flow.Linear.runs_iff.mp rejected

def convert (v : V) : ResultCode ArraySearch.Offset :=
  match v with
  | .object _ => .blocked "user coercion"
  | _ => .read fun h =>
    (Flow.Linear.isolate (project h) (EditScripts.EditFlow.convert v)).bind fun out =>
      match out.1 with
      | .normal n => .done (.normal n)
      | .typeError => .done .typeError
      | _ => .blocked "coercion threw"

theorem convert_effect (v h) : effect (convert v) h = SpeciesEdits.convert h v := by
  cases v with
  | object => rfl
  | symbol id | primitive id =>
    rw [convert,effect,sequence,Flow.Linear.isolate_eq,EditScripts.EditFlow.convert_effect,
      SpeciesEdits.convert] <;> try (intro _ eq; cases eq)
    dsimp only
    generalize CallbackScripts.offset _ _ = result
    cases result with
    | none => rfl
    | some pair => obtain ⟨a,t⟩ := pair; cases a <;> rfl

end JsProof.Test262.SpeciesEdits.EditFlow
