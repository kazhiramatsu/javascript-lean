import Test262AsyncPromiseCapabilityLaunch

/-!
The ordinary cases use the existing PromiseMethod engine. Only the derived custom result uses an externally supplied resolving pair. No result settlement is manufactured for that object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (World Pair Handler Job Segment Delta)
open Async (Outcome bind_some)

def receiver (r : Outcome) : Handler :=
  if r.isRejection then .done else .callback [.assert (.same .argument (.read "object")),notify]

def externalCall (w : World) (r : Outcome) : Option World := do
  let (answer,t) ← PromiseMethod.callback w ⟨1,PromiseMethod.value r⟩ (receiver r)
  let .fulfilled _ := answer | none
  return t

def handle (f : File) (w : World) (j : Job) : Option World :=
  if f.exotic then
    match j with
    | (.reaction _ (.thenPair .absent .absent),r) => externalCall w r
    | _ => none
  else PromiseMethod.handle w j

def File.engine (f : File) : Reactions.Engine World Job :=
  ⟨fun s => s.tasks.queue,PromiseMethod.pop,handle f⟩

variable {f : File} {s t : World} {r : Outcome} {job : Job} {jobs : List Job}

theorem external_segment (h : externalCall s r = some t) : Segment s t := by
  unfold externalCall at h
  obtain ⟨⟨answer,_⟩,used,h⟩ := bind_some h
  cases answer with
  | rejected => cases h
  | fulfilled => cases h; exact Segment.callback used

theorem handle_segment (h : handle f s job = some t) : Segment s t := by
  unfold handle at h
  split at h
  · split at h
    · exact external_segment h
    · cases h
  · exact Segment.job h

theorem job_effects (run : Reactions.Runs f.engine s jobs t) :
    Delta s.record t.record := by
  apply run.monotone World.record Delta Delta.refl (fun _ _ _ a b => a.trans b)
  intro w v j js _ h
  exact (handle_segment (f := f) (s := PromiseMethod.pop w) (job := j) h).effects

theorem job_promises (run : Reactions.Runs f.engine s jobs t) :
    ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  apply Async.change_history World.tasks (fun _ => rfl) _ run
  intro w v j js q h
  have before : (PromiseMethod.pop w).tasks = { w.tasks with queue := js } := by
    change w.tasks.queue = j :: js at q
    change { w.tasks with queue := w.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (handle_segment (f := f) (s := PromiseMethod.pop w) (job := j) h).tasks

theorem delivered {id : Nat} (run : Reactions.Runs f.engine s jobs t)
    (valid : id < s.tasks.fresh) (ready : s.tasks.lookup id = some (.settled r)) :
    t.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem later_ignored {cap : Pair} (run : Reactions.Runs f.engine s jobs t)
    (old : s.claimed.contains cap.token = true) (later : Outcome) : t.attempt cap later = some t :=
  PromiseMethod.ignored ((job_effects run).kept old) later

end JsProof.Test262.AsyncPromiseCapability
