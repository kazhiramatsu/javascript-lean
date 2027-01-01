import FlowAsyncPromiseInputsSubscribe

/-! The final resolver calls run only after registration of every observer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInputsComposition
open AsyncPromiseInputs
open AsyncPromiseOrder (State Listener Entry)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (listen listen_eq)

def install (o : Origin) (client : Client) : Code Context :=
  .read fun s => (listen o.cap.dest (.client marker)).bind fun _ =>
    .read fun t =>
      let c := Context.mk o s.world.fresh t.world.fresh
      (notice c client.direct).bind fun _ =>
        (independent client).bind fun _ => .done c

def splitSnapshot (p : Snapshot) := (p.context,p.state)

theorem install_eq (o : Origin) (client : Client) (s : State) :
    effect (install o client) s = (attach o s client).map splitSnapshot := by
  rw [install,effect,Flow.Linear.resume,listen_eq,attach]
  cases s.listen o.cap.dest (.client marker) with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,Flow.Linear.resume,notice_eq]
    let c := Context.mk o s.world.fresh t.world.fresh
    cases postLink t c client.direct with
    | none => rfl
    | some u =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.resume,independent_eq]
      cases finishSetup u client <;> rfl

def launch (f : File) : Code Context :=
  (prepare f).bind fun o => (install o f.client).bind fun c =>
    (statements f.later).bind fun _ => .done c

theorem launch_eq (f : File) :
    effect (launch f) (root f) = f.launch.map splitSnapshot := by
  rw [launch,Flow.Linear.sequence,prepare_eq,File.launch]
  cases prefixRun f with
  | none => rfl
  | some p =>
    obtain ⟨o,s⟩ := p
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,install_eq]
    cases attach o s f.client with
    | none => rfl
    | some snap =>
      dsimp only [Option.bind_eq_bind,Option.map,Option.bind,splitSnapshot]
      rw [Flow.Linear.resume,statements_eq]
      cases PromiseMethod.scriptRun snap.state.world f.later <;> rfl

theorem launch_iff {f : File} {c : Context} {s : State} :
    effect (launch f) (root f) = some (c,s) ↔ f.launch = some ⟨c,s⟩ := by
  rw [launch_eq]
  cases f.launch with
  | none => constructor <;> intro eq <;> cases eq
  | some v =>
    obtain ⟨ctx,t⟩ := v
    constructor <;> intro eq <;> cases eq <;> rfl

theorem registration {f : File} {c : Context} {s : State} :
    Flow.Runs machine (launch f) (root f) c s ↔ ∃ o t u,
      Flow.Runs machine (prepare f) (root f) o t ∧
      Flow.Runs machine (install o f.client) t c u ∧
      Flow.Runs machine (statements f.later) u () s := by
  rw [Flow.Linear.runs_iff,launch_iff,AsyncPromiseInputs.launch_iff]
  constructor
  · rintro ⟨o,t,⟨c,u⟩,w,a,b,d,eq⟩
    cases eq
    refine ⟨o,t,u,Flow.Linear.runs_iff.mpr (prepare_eq f |>.trans a),
      Flow.Linear.runs_iff.mpr ?_,Flow.Linear.store_iff.mpr ?_⟩
    · rw [install_eq,b]; rfl
    · rw [statements_eq,d]; rfl
  · rintro ⟨o,t,u,a,b,d⟩
    rw [Flow.Linear.runs_iff,prepare_eq] at a
    rw [Flow.Linear.runs_iff,install_eq] at b
    rw [Flow.Linear.store_iff,statements_eq] at d
    cases installed : attach o t f.client with
    | none => rw [installed] at b; cases b
    | some snap =>
      obtain ⟨c',u'⟩ := snap
      rw [installed] at b
      cases b
      cases later : PromiseMethod.scriptRun u'.world f.later with
      | none => rw [later] at d; cases d
      | some w =>
        rw [later] at d
        cases d
        exact ⟨o,t,⟨c',u'⟩,w,a,installed,later,rfl⟩

end JsProof.Test262.AsyncPromiseInputsComposition
