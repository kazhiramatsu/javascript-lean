import Test262AsyncPromiseFinallyDispatch

/-!
Every admitted dispatch preserves existing host evidence and prior claims, and obeys the common local transition relation even when a wrapper throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome bind_some)
open PromiseMethod (Pair Segment Job)

variable {s t : State} {f : File} {cap child : Pair} {r : Outcome} {a : Application}
  {dest id : Nat} {j : Job} {task : Task}

theorem adopted_segment (h : adopted s cap a = some t) :
    Segment s.world t.world := by
  cases a <;> exact attempt_segment h

theorem cleanup_segment (h : cleanup f s cap r = some t) :
    Segment s.world t.world := by
  unfold cleanup at h
  obtain ⟨⟨_,_⟩,resolve,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,listen,h⟩ := bind_some h
  exact (((handler_segment s cap r 0).trans (resolve_segment resolve)).trans
    (register_segment listen)).trans (adopted_segment h)

theorem returned_segment (h : returned s cap r = some t) :
    Segment s.world t.world := by
  unfold returned at h
  split at h
  · exact attempt_segment h
  · obtain ⟨⟨_,_⟩,create,h⟩ := bind_some h
    exact ((handler_segment s cap r 1).trans (immediate_segment create)).trans
      (attempt_segment h)

theorem dispatched_segment (h : dispatched s cap a = some t) :
    Segment s.world t.world := by
  cases a with
  | entered => cases h; exact .refl _
  | denied => exact attempt_segment h

theorem assimilate_segment (h : assimilate f s dest id = some t) :
    Segment s.world t.world := by
  unfold assimilate at h
  obtain ⟨⟨_,_⟩,listen,h⟩ := bind_some h
  have log := Segment.log s.world (.dispatch dest (.promise id)) rfl (fun _ => rfl)
  exact ((log.trans (Segment.issue _)).trans (register_segment listen)).trans
    (dispatched_segment h)

theorem native_segment (h : s.native j = some t) : Segment s.world t.world := by
  unfold State.native at h
  obtain ⟨_,ok,h⟩ := bind_some h
  cases h
  exact Segment.job ok

theorem forward_segment (h : forward f s cap child r = some t) :
    Segment s.world t.world := by
  unfold forward at h
  split at h
  · exact attempt_segment h
  · exact native_segment h

theorem dispatch_segment (h : dispatch f s task = some t) :
    Segment s.world t.world := by
  cases task with
  | cleanup => exact cleanup_segment h
  | returned => exact returned_segment h
  | observer => exact observer_segment h
  | assimilate => exact assimilate_segment h
  | forward => exact forward_segment h
  | native => exact native_segment h

theorem handle_segment (h : handle f s j = some t) : Segment s.world t.world := by
  obtain ⟨_,_,ok⟩ := bind_some h
  exact dispatch_segment ok

end JsProof.Test262.AsyncPromiseFinally
