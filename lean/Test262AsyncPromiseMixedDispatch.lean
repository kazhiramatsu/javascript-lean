import Test262AsyncPromiseMixedWatch

/-!
Direct user jobs and element reactions are registered at launch. Successful cleanup may also enqueue native restore, assimilation and forwarding jobs. Only registered jobs are decoded via the fixed listener table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open PromiseMethod (World Pair Job Segment)
open AsyncPromiseOrder (State Group Listener Entry decode)
open Async (Outcome bind_some)

def respond (f : File) (c : Context) (s : State) (l : Listener) (r : Outcome) : Option World :=
  if l.cap = c.watcher then watch f c s r else
  match PromiseMethod.lookup l.cap c.rules with
  | some rule => invoke rule s.world l.cap r
  | none => AsyncPromiseOrder.respond s l r

def process (f : File) (c : Context) (s : State) (j : Job) : Option State := do
  let l ← decode s j
  let w ← respond f c s l j.2
  return s.advance l j.2 w

def registered (j : Job) : Bool :=
  match j.1 with
  | .reaction .. => true
  | _ => false

def handle (f : File) (c : Context) (s : State) (j : Job) : Option State :=
  if registered j then process f c s j else
    s.replace <$> PromiseMethod.handle s.world j

def engine (f : File) (c : Context) : Reactions.Engine State Job :=
  ⟨fun s => s.world.tasks.queue,AsyncPromiseOrder.pop,handle f c⟩

variable {f : File} {c : Context} {s t : State} {j : Job}

theorem response_segment {l : Listener} {r : Outcome} {w : World}
    (ok : respond f c s l r = some w) : Segment s.world w := by
  unfold respond at ok
  split at ok
  · exact watch_segment ok
  · split at ok
    · exact invoke_segment ok
    · exact AsyncPromiseOrder.response_effect ok

theorem process_iff :
    process f c s j = some t ↔
      ∃ l w, decode s j = some l ∧ respond f c s l j.2 = some w ∧ t = s.advance l j.2 w := by
  unfold process
  constructor
  · intro h
    obtain ⟨l,found,h⟩ := bind_some h
    obtain ⟨w,called,h⟩ := bind_some h
    cases h
    exact ⟨l,w,found,called,rfl⟩
  · rintro ⟨l,w,found,called,rfl⟩
    rw [found]
    change (respond f c s l j.2 >>= _) = _
    rw [called]
    rfl

theorem native_case (internal : registered j = false) (ok : handle f c s j = some t) :
    ∃ w, PromiseMethod.handle s.world j = some w ∧ t = s.replace w := by
  rw [handle,internal] at ok
  cases result : PromiseMethod.handle s.world j with
  | none => rw [result] at ok; cases ok
  | some w => rw [result] at ok; cases ok; exact ⟨_,rfl,rfl⟩

theorem handle_segment (ok : handle f c s j = some t) : Segment s.world t.world := by
  cases selected : registered j with
  | false =>
    obtain ⟨_,ran,rfl⟩ := native_case selected ok
    exact Segment.job ran
  | true =>
    rw [handle,selected] at ok
    obtain ⟨_,_,_,ran,rfl⟩ := process_iff.mp ok
    exact response_segment ran

end JsProof.Test262.AsyncPromiseMixed
