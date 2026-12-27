import Test262PromiseMethodOnce

/-! Each supported job extends the host trace, capability trace and sequence
    array without rewriting earlier observations. Its queue operations
    obey the same Local relation as ordinary Promise reactions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Async (Outcome bind_some)
variable {s t : World} {v : Async.Value} {id : Nat} {r out : Outcome}
  {f : Frame} {reject : Bool} {cap : Pair} {handler : Handler}

theorem Segment.immediate (h : immediate s reject v = some (id,t)) :
    Segment s t := by
  cases reject <;> cases v <;> first
    | rw [reused] at h; cases h; exact refl _
    | unfold PromiseMethod.immediate at h
      obtain ⟨_,done,h⟩ := bind_some h
      cases h
      exact (allocate _).trans (attempt done)

theorem Segment.beforeThen (h : beforeThen s id = some t) : Segment s t := by
  unfold PromiseMethod.beforeThen at h
  cases result : s.getThen (.promise id) <;> rw [result] at h
  · cases h
  · cases h
  · rename_i m
    cases m with
    | builtin => cases h; exact refl _
    | wrapper => exact append h
    | custom => cases h

theorem Segment.body {code : List Command} (h : body f s code = some (out,t)) :
    Segment s t := by
  induction code generalizing s with
  | nil => cases h; exact refl _
  | cons cmd rest ih =>
    cases cmd with
    | exit =>
      rw [PromiseMethod.body] at h
      obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
      cases h
      exact eval read
    | report =>
      rw [PromiseMethod.body] at h
      obtain ⟨⟨a,u⟩,read,h⟩ := bind_some h
      exact ((eval read).trans (report u a)).trans (ih h)
    | assert =>
      rw [PromiseMethod.body] at h
      obtain ⟨⟨ok,u⟩,decision,h⟩ := bind_some h
      cases ok with
      | true => exact ((test decision).trans (check u true)).trans (ih h)
      | false =>
        cases h
        exact ((test decision).trans (check u false)).trans (object (u.check false))
    | «unless» msg text =>
      rw [PromiseMethod.body] at h
      obtain ⟨⟨ok,u⟩,decision,h⟩ := bind_some h
      cases ok with
      | true => exact (test decision).trans (ih h)
      | false =>
        cases h
        exact (test decision).trans (report u (.scalar (.text text)))
    | push =>
      rw [PromiseMethod.body] at h
      obtain ⟨_,step,h⟩ := bind_some h
      exact (append step).trans (ih h)

theorem Segment.callback (h : callback s f handler = some (out,t)) : Segment s t := by
  let u := s.log (.argumentCount f.arity)
  have count := log s (.argumentCount f.arity) rfl (fun _ => rfl)
  cases handler with
  | absent => cases h
  | done => cases h; exact count.trans (report u f.arg)
  | callback => rw [PromiseMethod.callback] at h; exact count.trans (body h)

theorem Segment.respond (h : respond s cap r handler = some t) : Segment s t := by
  cases handler with
  | absent => rw [PromiseMethod.respond] at h; exact attempt h
  | _ =>
    rw [PromiseMethod.respond] at h
    obtain ⟨⟨_,_⟩,call,finish⟩ := bind_some h
    exact (callback call).trans (attempt finish)
    intro eq; cases eq

theorem Segment.cleaned (h : cleaned s cap r out = some t) : Segment s t := by
  cases out with
  | rejected => rw [PromiseMethod.cleaned] at h; exact attempt h
  | fulfilled =>
    rw [PromiseMethod.cleaned] at h
    obtain ⟨⟨_,_⟩,ready,h⟩ := bind_some h
    obtain ⟨w,entered,h⟩ := bind_some h
    obtain ⟨_,sub,h⟩ := bind_some h
    have initial := (immediate ready).trans (beforeThen entered)
    exact (((initial.trans (allocate w)).trans (listen sub)).trans (attempt h))

theorem Segment.cleanup (h : cleanup s cap r handler = some t) : Segment s t := by
  cases handler with
  | absent => rw [PromiseMethod.cleanup] at h; exact attempt h
  | _ =>
    rw [PromiseMethod.cleanup] at h
    obtain ⟨⟨_,_⟩,call,finish⟩ := bind_some h
    exact (callback call).trans (cleaned finish)
    intro eq; cases eq

theorem Segment.reaction {link : Link} (h : reaction s cap r link = some t) : Segment s t := by
  have first := log s (.handler cap.dest r) rfl (fun _ => rfl)
  cases link with
  | thenPair => rw [PromiseMethod.reaction] at h; exact first.trans (respond h)
  | cleanup => rw [PromiseMethod.reaction] at h; exact first.trans (cleanup h)

theorem Segment.native (h : native s cap v = some t) : Segment s t := by
  cases v with
  | promise => exact (allocate s).trans (listen h)
  | _ => cases h

theorem Segment.assimilate {method : Method} (h : assimilate s id v method = some t) :
    Segment s t := by
  let u := s.log (.dispatch id v)
  have begin := (log s (.dispatch id v) rfl (fun _ => rfl)).trans (issue u)
  cases method with
  | custom => exact begin.trans (calls h)
  | builtin => exact begin.trans (native h)
  | wrapper =>
    unfold PromiseMethod.assimilate at h
    obtain ⟨_,step,h⟩ := bind_some h
    exact (begin.trans (append step)).trans (native h)

theorem Segment.job {j : Job} (h : handle s j = some t) : Segment s t := by
  obtain ⟨tag,result⟩ := j
  cases tag with
  | reaction => rw [handle] at h; exact reaction h
  | restore =>
    cases result <;> rw [handle,PromiseMethod.restore] at h <;> exact attempt h
  | forward =>
    rw [handle,PromiseMethod.forward] at h
    obtain ⟨_,step,h⟩ := bind_some h
    exact (attempt step).trans (attempt h)
  | assimilate =>
    cases result with
    | rejected => cases h
    | fulfilled val =>
      cases val with
      | scalar d =>
        cases d with
        | undef => rw [handle] at h; exact assimilate h
        | _ => cases h
      | _ => cases h

end JsProof.Test262.PromiseMethod
