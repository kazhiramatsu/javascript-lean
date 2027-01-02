import FlowClassStringCallbackDeclare

/-! Resolve the specific callback identity for this action and carry the
    post-call heap, including any new conversion or error objects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCallback.CallFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open Values (Text)
open Strings.Replacement (Mode)
variable {h t : World}
variable {port : Port} {body : Callback}

def action (env : Environment) (a : Action) : Code Unit :=
  fetch (resolve env a.name) fun (fn,b) =>
    (invokePlan fn (callback b) b.call a.mode a.subject a.search).bind fun out =>
      observeResult out.result a.expected

theorem action_iff {env a} : Runs machine (action env a) h () t ↔ Step env a h t := by
  rw [action,Step]
  cases resolve env a.name with
  | none => exact ⟨fun no => (by cases no),fun ⟨_,_,_,eq,_⟩ => (by cases eq)⟩
  | some pair =>
    obtain ⟨fn,b⟩ := pair
    rw [fetch,Runs.bind_iff]
    constructor
    · rintro ⟨out,_,exec,obs⟩
      obtain ⟨ran,eq⟩ := (evaluated_iff (implemented b)).mp exec
      rw [← eq] at obs
      obtain ⟨seen,rfl⟩ := observe_iff.mp obs
      exact ⟨fn,b,out,rfl,ran,seen,rfl⟩
    rintro ⟨_,_,out,eq,ran,seen,rfl⟩
    cases eq
    exact ⟨_,_,(evaluated_iff (implemented _)).mpr ⟨ran,rfl⟩,
      observe_iff.mpr ⟨seen,rfl⟩⟩

theorem step_iff {env a} : step env a h = some t ↔ Step env a h t := by
  refine ⟨stepped,?_⟩
  rintro ⟨_,_,out,hit,ran,seen,rfl⟩
  rw [step,hit]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [restored.mpr ran]
  dsimp only [Option.bind_some]
  exact ite_eq_left (observes_iff.mpr seen)

def Visits (env : Environment) (xs : List Action) (h t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (action env) xs) h)
    (Flow.VM.start (.done ()) t)

theorem visits_iff {env xs} : Visits env xs h t ↔ Sequence env xs h t := by
  rw [Visits,Flow.VM.execution_iff]
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq;exact .done,fun ran => by cases ran;rfl⟩
  | cons a xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩;exact .next (action_iff.mp first) (ih.mp rest)
    intro ran
    cases ran with
    | next first rest => exact ⟨_,action_iff.mpr first,ih.mpr rest⟩

theorem append {env xs ys} :
    Visits env (xs ++ ys) h t ↔ ∃ u, Visits env xs h u ∧ Visits env ys u t :=
  Flow.Series.trace_append

end JsProof.Test262.StringCallback.CallFlow
