import FlowProfileActions

/-!
The observed position is written once, before applying its slot. This
records holes, seeds and failing reads as well as calls that throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile
open Observation (exit record)
open Objects (Completion Outcome)
open Objects.ArrayCallback (Ops Progress Control Event Trail Tick nextStep)

variable {S : Type} {ops : Ops S} {q : Objects.ArrayCallback.Loop S}
  {r : Input} {h : Store S} {p : Progress} {pos : Nat}

def advance (log : List Event) (step : Tick S) : Exit Control × State S :=
  (exit id step.result,⟨step.heap,step.event :: log⟩)

theorem note_then {h : Store S} {log : List Event} {p : Progress} {k : Nat}
    {v : Objects.Completion (Option Val)} {job : Task S Control}
    {obs : Option (Tick S)}
    (step : Corresponds (machine q.ops) ⟨h,⟨k,v,q.plan p k v⟩ :: log⟩ job obs (advance log)) :
    Corresponds (machine q.ops) ⟨h,log⟩
      ((note (view q) p k (exit id v)).bind (fun _ => job)) obs (advance log) := by
  rw [note,Observation.record_exit]
  have same : (view q).plan p k v = q.plan p k v := by
    cases v with
    | normal x => cases x <;> rfl
    | _ => rfl
  rw [← same] at step
  exact .read (.write step)

theorem tick (q : Objects.ArrayCallback.Loop S) (h : Store S) (log : List Event)
    (p : Progress) (pos : Nat) :
    Corresponds (machine q.ops) ⟨h,log⟩
      (Algorithm.tick (hooks q.ops) (view q) p ((view q).index pos))
      (q.tick h p pos) (advance log) := by
  let k := q.window.index pos
  rw [Algorithm.tick,Objects.ArrayCallback.Loop.tick]
  apply (probe q h k log).bind
  rintro ⟨v,u⟩ _
  apply note_then (p := p) (k := k) (v := v)
  refine (consume q u p k v (⟨k,v,q.plan p k v⟩ :: log)).map ?_
  intro out _
  rfl

def finish (log : List Event) (tr : Trail S) : Reply × State S :=
  (exit id tr.result,⟨tr.heap,tr.events.reverse ++ log⟩)

theorem prepend (log : List Event) (ev : Event) (tr : Trail S) :
    finish log (tr.prepend ev) = finish (ev :: log) tr := by
  unfold finish Objects.ArrayCallback.Trail.prepend
  dsimp only
  rw [List.reverse_cons,List.append_assoc]
  rfl

end JsProof.Flow.Callback.Profile
