import Test262AsyncThenableDelta

/-!
Preservation through unbounded command lists, nested closure capture and arbitrary successful registration prefixes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open Async (bind_some Outcome)
open PromiseMethod (Pair Segment)

variable {s t : State} {cap : Pair} {r : Outcome}

theorem Step.attempt (h : s.attempt cap r = some t) : Step s t := by
  unfold State.attempt at h
  obtain ⟨_,hit,h⟩ := bind_some h
  cases h
  exact replace (Segment.attempt hit)

theorem Step.request (h : s.request cap r = some t) : Step s t := by
  unfold State.request at h
  obtain ⟨_,hit,h⟩ := bind_some h
  cases h
  exact (attempt hit).trans (note _ (.request _ _ _) rfl rfl rfl)

theorem Step.push {n : Nat} (h : s.push n = some t) : Step s t := by
  unfold State.push at h
  obtain ⟨_,hit,h⟩ := bind_some h
  cases h
  exact (replace (Segment.append hit)).trans (note _ (.push n) rfl rfl rfl)

theorem Step.action {a : Action} (h : action cap s a = some t) : Step s t := by
  cases a with
  | invoke _ => exact request h
  | increment => cases h; exact inc s
  | push _ => exact push h

theorem Step.commands {ops : List Action} (h : commands cap s ops = some t) : Step s t := by
  induction ops generalizing s with
  | nil => cases h; exact refl _
  | cons op rest ih =>
    rw [AsyncThenable.commands] at h
    obtain ⟨_,hit,h⟩ := bind_some h
    exact (action hit).trans (ih h)

theorem Step.listen {i : Nat} {cb : Callback} (h : s.listen i cb = some t) : Step s t := by
  unfold State.listen at h
  obtain ⟨_,hit,h⟩ := bind_some h
  cases h
  exact ⟨(Segment.allocate s.world).trans (Segment.listen hit),.refl _⟩

theorem Step.enter {b : Body} (h : enter s cap b = some t) : Step s t := by
  cases b with
  | now ops abrupt =>
    rw [AsyncThenable.enter] at h
    obtain ⟨_,hit,h⟩ := bind_some h
    cases abrupt with
    | none => cases h; exact commands hit
    | some _ => exact (commands hit).trans (request h)
  | later executorCode closure =>
    rw [AsyncThenable.enter] at h
    obtain ⟨_,hit,h⟩ := bind_some h
    exact ((executor s).trans (commands hit)).trans (listen h)

theorem Step.resume {outer : Pair} {ops : List Action}
    (h : resume s outer cap ops = some t) : Step s t := by
  unfold AsyncThenable.resume at h
  obtain ⟨_,hit,h⟩ := bind_some h
  exact ((note s (.resume outer) rfl rfl rfl).trans (commands hit)).trans (attempt h)

theorem Step.enqueue {i : Nat} {v : Async.Value} (h : enqueue s i v = some t) :
    Step s t := by
  unfold AsyncThenable.enqueue at h
  obtain ⟨_,hit,h⟩ := bind_some h
  exact ((allocate s).trans (attempt hit)).trans (listen h)

theorem Step.register {i : Nat} {xs : List Async.Value} (h : register s i xs = some t) :
    Step s t := by
  replace h := (register_iff _ _ _ _).mp h
  induction h with
  | stop => exact refl _
  | next hit _ ih => exact (enqueue hit).trans ih

theorem Step.observe {chained : Bool} (h : s.observe chained = some t) : Step s t := by
  unfold State.observe at h
  obtain ⟨_,hit,h⟩ := bind_some h
  cases chained with
  | false => cases h; exact listen hit
  | true => exact (listen hit).trans (listen h)

theorem Step.setup {f : File} (h : f.setup = some t) : Step f.initial t := by
  unfold File.setup at h
  cases seq : f.sequence with
  | none => rw [seq] at h; cases h; exact refl _
  | some p => cases p; rw [seq] at h; exact push h

theorem Step.start {f : File} (h : f.start = some t) : Step f.initial t := by
  unfold File.start at h
  obtain ⟨_,h⟩ := AsyncPromiseIter.guardSome h
  obtain ⟨_,init,h⟩ := bind_some h
  obtain ⟨_,install,h⟩ := bind_some h
  exact (((setup init).trans (allocate _)).trans (register install)).trans (observe h)

end JsProof.Test262.AsyncThenable
