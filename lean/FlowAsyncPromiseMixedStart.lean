import FlowAsyncPromiseMixedInput
import Test262AsyncPromiseMixedLaunch

/-!
Record the watcher address after every input and element registration.
A separate final listener reports the watcher outcome to the host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseMixedComposition
open AsyncPromiseMixed
open AsyncPromiseOrder (State Listener Entry Group Rows)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (listen listen_eq collect collect_eq)

def watcher (g : Group) : Code Unit :=
  .read fun s =>
    (listen g.cap.dest (.client ⟨.absent,.absent⟩)).bind fun _ =>
      listen s.world.fresh.dest (.client ⟨.done,.done⟩)

theorem watcher_eq (g : Group) (s : State) :
    store (watcher g) s = AsyncPromiseMixed.subscribe s g := by
  rw [watcher,Flow.Linear.store_read,Flow.Linear.store_then,listen_eq,AsyncPromiseMixed.subscribe]
  cases s.listen g.cap.dest (.client ⟨.absent,.absent⟩) with
  | none => rfl
  | some t => exact listen_eq s.world.fresh.dest _ t

def launch (f : File) : Code Context :=
  (many [] f.values).bind fun p => .read fun t =>
    let g := t.makeGroup f.op p.1.length
    (collect f.op p.1).bind fun v => insist (v.same (.promise g.cap.dest)) <|
      .read fun u =>
        (watcher g).bind fun _ => .done ⟨g,p.2,u.world.fresh⟩

theorem launch_eq (f : File) :
    effect (launch f) f.initial = f.launch.map (fun p => (p.context,p.state)) := by
  rw [launch,Flow.Linear.sequence,many_eq,File.launch]
  cases inputs f.initial [] f.values with
  | none => rfl
  | some p =>
    obtain ⟨vs,rules,t⟩ := p
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind,paired]
    rw [effect,Flow.Linear.sequence,collect_eq]
    cases AsyncPromiseOrder.collect t f.op vs with
    | none => rfl
    | some q =>
      obtain ⟨v,u⟩ := q
      dsimp only [Option.bind_eq_bind,Option.bind]
      let g := t.makeGroup f.op vs.length
      cases v.same (.promise g.cap.dest) with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,effect,Flow.Linear.resume,watcher_eq]
        cases AsyncPromiseMixed.subscribe u g <;> rfl

theorem launch_iff {f : File} {c : Context} {s : State} :
    effect (launch f) f.initial = some (c,s) ↔ f.launch = some ⟨c,s⟩ := by
  rw [launch_eq]
  cases f.launch with
  | none => constructor <;> intro h <;> cases h
  | some v =>
    obtain ⟨ctx,t⟩ := v
    constructor <;> intro h <;> cases h <;> rfl

theorem registration {f : File} {c : Context} {s : State}
    (run : Flow.Runs machine (launch f) f.initial c s) :
    ∃ vs t u, Flow.Runs machine (many [] f.values) f.initial (vs,c.rules) t ∧
      Flow.Runs machine (collect f.op vs) t (.promise c.group.cap.dest) u ∧
      c.group = t.makeGroup f.op vs.length ∧ c.watcher = u.world.fresh ∧
      Flow.Runs machine (watcher c.group) u () s := by
  rw [Flow.Linear.runs_iff,launch_iff] at run
  obtain ⟨vs,t,u,step,go,group,id,sub⟩ := (launch_ok run).eager
  refine ⟨vs,t,u,many_iff.mpr step,Flow.Linear.runs_iff.mpr ?_,group,id,
    Flow.Linear.store_iff.mpr ?_⟩
  · rwa [collect_eq]
  · rwa [watcher_eq]

end JsProof.Test262.AsyncPromiseMixedComposition
