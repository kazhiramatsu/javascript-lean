import Test262AsyncThenableBlock

/-!
Every job kind preserves the two effect journals, including exceptions and direct $DONE complaints.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open Async (Outcome bind_some)
open PromiseMethod (Pair Job)

variable {s t : State} {cap : Pair} {r : Outcome} {f : File}

theorem Step.propose {result : Option Outcome} (h : s.propose result = some t) :
    Step s t := by
  cases result with
  | none => cases h; exact refl s
  | some _ => exact attempt h

theorem Step.element {i : Nat} (h : element f s i cap r = some t) : Step s t := by
  unfold AsyncThenable.element at h
  obtain ⟨_,h⟩ := AsyncPromiseIter.guardSome h
  obtain ⟨_,hit,h⟩ := bind_some h
  exact ((receive s i r).trans (propose hit)).trans (attempt h)

theorem Step.publish {d : Decision} {chained : Bool}
    (h : publish s chained cap r d = some t) : Step s t := by
  cases d with
  | verified =>
    cases chained with
    | false => exact ((check s true).trans (report _ Async.undef)).trans (attempt h)
    | true => exact (check s true).trans (attempt h)
  | assertion => exact (check s false).trans (attempt h)
  | complaint msg => exact (report s (.scalar (.text msg))).trans (attempt h)
  | propagate => exact attempt h

theorem Step.inspect (h : inspect f s cap r = some t) : Step s t := by
  unfold AsyncThenable.inspect at h
  obtain ⟨valid,h⟩ := AsyncPromiseIter.guardSome h
  obtain ⟨_,_,h⟩ := bind_some h
  have empty : s.sample = none := by
    cases eq : s.sample with
    | none => rfl
    | some _ => rw [eq] at valid; cases valid
  exact (snapshot empty _).trans (publish h)

theorem Step.hostJob (h : AsyncThenable.report s cap r = some t) : Step s t :=
  (report s (PromiseMethod.value r)).trans (attempt h)

theorem Step.react {cb : Callback} (h : react f s cap r cb = some t) : Step s t := by
  cases cb with
  | element i => exact element h
  | inspect => exact inspect h
  | report => exact hostJob h
  | delayed captured code =>
    rw [AsyncThenable.react] at h
    exact resume (AsyncPromiseIter.guardSome h).2

theorem Step.perform {w : Work} (h : perform f s w = some t) : Step s t := by
  cases w with
  | dispatch id receiver b => exact (dispatch s id receiver).trans (enter h)
  | reaction cap r cb => exact react h

theorem Step.handle {j : Job} (h : handle f s j = some t) : Step s t := by
  unfold AsyncThenable.handle at h
  obtain ⟨_,_,h⟩ := bind_some h
  exact perform h

end JsProof.Test262.AsyncThenable
