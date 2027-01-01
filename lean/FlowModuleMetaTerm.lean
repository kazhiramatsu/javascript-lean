import FlowModuleMetaObject

/-!
Read and test metadata in left-to-right order. Evaluate a script attempt
only on a recognized violation. Calling or constructing the metadata
object still acquires its identity before producing a TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleMetaComposition
open ModuleMeta (World Action)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleMeta (Term Test Attempt)

def eval (owner : String) : Term → Code Objects.Value
  | .current | .immediate => current owner
  | .literal d => .done (.primitive d)
  | .variable x => query fun s => ModuleMeta.read s owner x
  | .call x => call owner x
  | .kind => inspect owner fun _ => some (.primitive (.text ((bytes "object").map Char.toNat)))
  | .inspect op => inspect owner fun obj => some (ModuleMeta.inspect obj op)
  | .property k => inspect owner fun obj => ModuleMeta.readData obj k
  | .descriptor k => inspect owner fun obj => if (obj.own (.string k)).isNone then some .undef else none
  | .remove k =>
    (edit owner (ModuleMeta.remove · k)).bind fun _ => .done (.primitive (.flag true))

def attempt (owner : String) : Attempt → Code Runtime.Error
  | .call | .construct => (current owner).bind fun _ => .done .typeError
  | .runEval direct text =>
    insist (ModuleMeta.rejectsScript direct text) (.done .syntaxError)

def test (owner : String) : Test → Code Bool
  | .equal positive lhs rhs =>
    (eval owner lhs).bind fun a =>
      (eval owner rhs).bind fun b => .done (decide (ModuleMeta.same a b = positive))
  | .throws expected op =>
    (attempt owner op).bind fun err => .done (decide (err = expected))

theorem eval_eq (owner : String) (t : Term) (s : World) :
    effect (eval owner t) s = ModuleMeta.eval s owner t := by
  cases t with
  | current | immediate | literal => rfl
  | «variable» x =>
    rw [eval,query_eq,ModuleMeta.eval]
    cases ModuleMeta.read s owner x <;> rfl
  | call => exact call_eq _ _ _
  | kind | inspect | property | descriptor => exact inspect_eq _ _ _
  | remove k =>
    rw [eval,Flow.Linear.sequence,edit_eq,ModuleMeta.eval]
    cases ModuleMeta.edit s owner (ModuleMeta.remove · k) <;> rfl

theorem attempt_eq (owner : String) (op : Attempt) (s : World) :
    effect (attempt owner op) s = ModuleMeta.attempt s owner op := by
  cases op with
  | runEval direct text =>
    rw [attempt,ModuleMeta.attempt]
    cases ModuleMeta.rejectsScript direct text <;> rfl
  | _ => rfl

theorem test_eq (owner : String) (t : Test) (s : World) :
    effect (test owner t) s = ModuleMeta.test s owner t := by
  cases t with
  | equal positive l r =>
    rw [test,Flow.Linear.sequence,eval_eq,ModuleMeta.test]
    rcases ModuleMeta.eval s owner l with _|⟨a,mid⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,eval_eq]
      rcases ModuleMeta.eval mid owner r with _|⟨_,_⟩ <;> rfl
  | throws expected op =>
    rw [test,Flow.Linear.sequence,attempt_eq,ModuleMeta.test]
    rcases ModuleMeta.attempt s owner op with _|⟨_,_⟩ <;> rfl

theorem script_error {s t : World} {owner : String} {direct : Bool} {text : Values.Text}
    {err : Runtime.Error} (run : Runs machine (attempt owner (.runEval direct text)) s err t) :
    ModuleMeta.ScriptError direct text ∧ err = .syntaxError ∧ t = s := by
  rw [Flow.Linear.runs_iff,attempt_eq] at run
  exact ModuleMeta.eval_error run

theorem operands {s t : World} {owner : String} {positive : Bool} {l r : Term}
    (run : Runs machine (test owner (.equal positive l r)) s true t) :
    ∃ a mid b, Runs machine (eval owner l) s a mid ∧ Runs machine (eval owner r) mid b t ∧
      ModuleMeta.same a b = positive := by
  rw [test,Flow.Runs.bind_iff] at run
  obtain ⟨a,mid,left,right⟩ := run
  obtain ⟨b,u,second,ok⟩ := Flow.Runs.bind_iff.mp right
  obtain ⟨valid,eq⟩ := Flow.Runs.done_iff.mp ok
  cases eq
  exact ⟨a,mid,b,left,second,of_decide_eq_true valid⟩

end JsProof.Test262.ModuleMetaComposition
