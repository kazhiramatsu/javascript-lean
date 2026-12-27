import Test262AsyncPromiseInputsLaunch

/-!
Preservation of promise and host effects throughout the synchronous prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (World Segment)
open AsyncPromiseOrder (State Setup)
open Async (bind_some)

variable {w u : World} {v : Async.Value} {s t : State} {o : Origin} {op : AsyncPromiseIter.Op}
  {first : Snapshot} {c : Context} {client : Client} {f : File}

theorem obtain_effect {fault : Fault} (h : fault.obtain w = some (v,u)) : Segment w u := by
  cases fault with
  | typeError | ordinaryError => exact Segment.eval (x := .errorObject) (f := {}) h
  | saved => exact Segment.eval (x := .read "error") (f := {}) h

theorem reject_effect {arg : Bad} (h : reject s arg = some (o,t)) : Setup s t := by
  unfold reject at h
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,get,h⟩ := bind_some h
  obtain ⟨_,attempt,h⟩ := bind_some h
  cases h
  exact .replace (((Segment.allocate _).trans (obtain_effect get)).trans (Segment.attempt attempt))

theorem readArray_effect {xs vs} (h : readArray w xs = some (vs,u)) : Segment w u := by
  induction xs generalizing w vs with
  | nil => cases h; exact .refl _
  | cons x xs ih =>
    rw [readArray] at h
    obtain ⟨⟨_,_⟩,eval,h⟩ := bind_some h
    obtain ⟨⟨_,_⟩,rest,h⟩ := bind_some h
    cases h
    exact (Segment.eval eval).trans (ih rest)

theorem dense_effect {xs} (h : dense s op v xs = some (o,t)) : Setup s t := by
  obtain ⟨_,_,_,array,collected,_⟩ := eager_iff.mp h
  exact (Setup.replace (readArray_effect array)).trans (Setup.collect collected)

theorem acquire_effect {arg : Source} (h : acquire s op arg = some (o,t)) : Setup s t := by
  cases arg with
  | broken bad =>
    have first : Setup s (argumentState s bad) := by
      cases bad with
      | errorObject => exact .replace (Segment.object _)
      | _ => exact .refl _
    exact first.trans (reject_effect h)
  | namedArray =>
    rw [acquire] at h
    obtain ⟨_,_,h⟩ := bind_some h
    exact dense_effect h
  | dense =>
    rw [acquire] at h
    obtain ⟨⟨_,_⟩,eval,h⟩ := bind_some h
    exact (Setup.replace (Segment.eval eval)).trans (dense_effect h)

theorem prefix_effect (h : prefixRun f = some (o,t)) : Setup (root f) t := by
  unfold prefixRun at h
  obtain ⟨_,script,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,ac,h⟩ := bind_some h
  obtain ⟨_,save,h⟩ := bind_some h
  cases h
  exact ((Setup.replace (Segment.script script)).trans (acquire_effect ac)).trans (Setup.store save)

theorem pulse_effect (h : pulse s = some t) : Setup s t := by
  unfold pulse at h
  obtain ⟨⟨_,_⟩,head,h⟩ := bind_some h
  obtain ⟨⟨_,_⟩,links,h⟩ := bind_some h
  cases h
  exact (Setup.replace (Segment.start head)).trans (Setup.chain links)

theorem finish_effect (h : finishSetup s client = some t) : Setup s t := by
  cases client with
  | pending => exact pulse_effect h
  | inspect => cases h; exact .refl _

theorem post_effect {direct : Bool} (h : postLink s c direct = some t) : Setup s t := by
  cases direct with
  | false => exact Setup.listen h
  | true => cases h; exact .refl _

theorem attach_effect (h : attach o s client = some first) : Setup s first.state := by
  unfold attach at h
  obtain ⟨_,watcher,h⟩ := bind_some h
  obtain ⟨_,report,h⟩ := bind_some h
  obtain ⟨_,finish,h⟩ := bind_some h
  cases h
  exact ((Setup.listen watcher).trans (post_effect report)).trans (finish_effect finish)

theorem launch_effect (h : f.launch = some first) : Setup (root f) first.state := by
  obtain ⟨_,_,_,_,prepare,watcher,later,rfl⟩ := launch_iff.mp h
  exact ((prefix_effect prepare).trans (attach_effect watcher)).trans (.replace (.script later))

end JsProof.Test262.AsyncPromiseInputs
