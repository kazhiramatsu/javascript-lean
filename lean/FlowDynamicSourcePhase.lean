import FlowLinear
import Test262DynamicSource

/-!
An import of a source object never links or evaluates the loaded module.
For the evaluation phase explicitly thread the state produced by linking
into the evaluation hook. The two hooks may fail or change any host state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicSourceComposition
open DynamicSource (Host Loaded Phase Response Operand Script Conversion Rejects calls requests)
open ModuleDynamic (Argument Cause)
open Flow.Linear (effect fetch machine)
open Flow (Runs)

variable {W : Type}

def source (value : Option Async.Value) : Flow.Linear.Code W Response :=
  match value with
  | none => .done (.reject .noSource)
  | some v => .done (.fulfill v)

def resume (api : Host W) (m : Loaded) : Phase → Flow.Linear.Code W Response
  | .source => source m.moduleSource
  | .evaluation => .read fun s => fetch (api.link m.record s) fun t =>
    .write t <| .read fun linked => fetch (api.evaluate m.record linked) fun (response,u) =>
      .write u (.done response)

theorem resume_eq (api : Host W) (m : Loaded) (p : Phase) (s : W) :
    effect (resume api m p) s = DynamicSource.continueImport api m s p := by
  cases p with
  | source =>
    rw [resume,DynamicSource.continueImport]
    cases m.moduleSource <;> rfl
  | evaluation =>
    rw [resume,effect,DynamicSource.continueImport]
    cases api.link m.record s with
    | none => rfl
    | some t =>
      dsimp only [fetch,effect,Option.bind_eq_bind,Option.bind]
      rcases api.evaluate m.record t with _|⟨response,u⟩ <;> rfl

theorem resume_iff {api : Host W} {m : Loaded} {p : Phase} {s t : W} {v : Response} :
    Runs machine (resume api m p) s v t ↔ DynamicSource.continueImport api m s p = some (v,t) := by
  rw [Flow.Linear.runs_iff,resume_eq]

theorem linked {api : Host W} {m : Loaded} {s t : W} {v : Response} :
    Runs machine (resume api m .evaluation) s v t ↔
      ∃ mid, api.link m.record s = some mid ∧ api.evaluate m.record mid = some (v,t) := by
  rw [resume_iff,DynamicSource.continueImport]
  exact Objects.Assign.bind_some_iff

theorem missing_source (api : Host W) (record : Modules.Record) (s : W) :
    Runs machine (resume api ⟨record,none⟩ .source) s (.reject .noSource) s := .done

theorem supplied_source (api : Host W) (record : Modules.Record) (s : W) (v : Async.Value) :
    Runs machine (resume api ⟨record,some v⟩ .source) s (.fulfill v) s := .done

theorem unchanged {api : Host W} {m : Loaded} {s t : W} {v : Response}
    (run : Runs machine (resume api m .source) s v t) : s = t := by
  rw [resume] at run
  cases e : m.moduleSource <;> rw [e] at run <;> cases run <;> rfl

end JsProof.Test262.DynamicSourceComposition
