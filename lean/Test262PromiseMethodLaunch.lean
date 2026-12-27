import Test262PromiseMethodJobs

/-! The synchronous setup phase queues jobs without running them. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Async (bind_some)

variable {s t : World} {id id' : Nat}

theorem Segment.start {head : Head} (h : start s head = some (id,t)) :
    Segment s t := by
  cases head with
  | existing =>
    rw [PromiseMethod.start] at h
    obtain ⟨v,_,h⟩ := bind_some h
    cases v <;> cases h
    exact refl _
  | immediate =>
    rw [PromiseMethod.start] at h
    obtain ⟨⟨_,_⟩,input,h⟩ := bind_some h
    exact (eval input).trans (immediate h)
  | construct =>
    rw [PromiseMethod.start] at h
    obtain ⟨_,step,h⟩ := bind_some h
    cases h
    exact (allocate s).trans (calls step)

theorem Segment.connect {link : Link} (h : connect s id link = some t) :
    Segment s t := by
  unfold PromiseMethod.connect at h
  obtain ⟨u,entered,h⟩ := bind_some h
  exact ((beforeThen entered).trans (allocate u)).trans (listen h)

theorem Segment.chain {links : List Link} (h : chain s id links = some (id',t)) :
    Segment s t := by
  induction links generalizing s id with
  | nil => cases h; exact refl _
  | cons link rest ih =>
    rw [PromiseMethod.chain] at h
    obtain ⟨_,step,h⟩ := bind_some h
    exact (connect step).trans (ih h)

theorem Segment.execute {op : Statement} (h : execute s op = some t) : Segment s t := by
  cases op with
  | reserve | array =>
    rw [PromiseMethod.execute] at h
    obtain ⟨_,_,h⟩ := bind_some h
    cases h
    exact refl s
  | init | thenable | poison =>
    rw [PromiseMethod.execute] at h
    obtain ⟨⟨_,_⟩,input,h⟩ := bind_some h
    dsimp only at h
    have result := put h
    exact (eval input).trans result
  | test => exact verify h
  | push => exact append h
  | accessor | overrideThen =>
    rw [PromiseMethod.execute] at h
    obtain ⟨v,_,h⟩ := bind_some h
    obtain ⟨_,_,h⟩ := bind_some h
    cases prop : s.getThen v <;> rw [prop] at h <;> cases h <;> exact refl s
  | wrapper =>
    rw [PromiseMethod.execute] at h
    obtain ⟨v,_,h⟩ := bind_some h
    cases v with
    | promise =>
      obtain ⟨_,_,h⟩ := bind_some h
      cases h
      exact refl s
    | _ => cases h
  | chain head links save =>
    rw [PromiseMethod.execute] at h
    obtain ⟨⟨_,_⟩,source,h⟩ := bind_some h
    obtain ⟨⟨_,_⟩,install,h⟩ := bind_some h
    have prefixSteps := (start source).trans (chain install)
    cases save with
    | none => cases h; exact prefixSteps
    | some => exact prefixSteps.trans (put h)
  | invoke =>
    rw [PromiseMethod.execute] at h
    obtain ⟨slot,_,h⟩ := bind_some h
    cases slot with
    | value => cases h
    | resolver => exact invoke h

theorem Segment.script {code : List Statement} (h : scriptRun s code = some t) :
    Segment s t := by
  induction code generalizing s with
  | nil => cases h; exact refl _
  | cons op rest ih =>
    rw [scriptRun] at h
    obtain ⟨_,step,h⟩ := bind_some h
    exact (execute step).trans (ih h)

end JsProof.Test262.PromiseMethod
