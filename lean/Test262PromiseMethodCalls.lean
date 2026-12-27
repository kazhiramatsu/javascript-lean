import Test262PromiseMethodDelta

/-! Synchronous effect proofs. An attempt to resolve a thenable records
    a pending dispatch and keeps the target unresolved. The original pair
    still ignores all later calls while that dispatch waits in the queue. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Async (Outcome bind_some)
variable {s t : World} {v : Async.Value} {id : Nat} {r : Outcome}
  {x : Expr} {f : Frame} {ok : Bool} {cap : Pair} {op : Test}

theorem Segment.put {name : String} {slot : Binding}
    (h : s.put name slot = some t) : Segment s t := by
  unfold World.put at h
  cases old : lookup name s.globals <;> rw [old] at h
  · cases h
  · rename_i oldValue
    cases oldValue with
    | resolver => cases h
    | value prev =>
      cases prev with
      | scalar d =>
        cases d <;> cases h
        exact refl s
      | _ => cases h

theorem Segment.eval (h : s.eval f x = some (v,t)) : Segment s t := by
  cases x <;> rw [World.eval] at h
  · cases h; exact refl s
  · obtain ⟨_,_,h⟩ := bind_some h
    cases h
    exact refl s
  · cases h; exact refl s
  · cases h; exact object s
  · cases h; exact object s
  · cases h; exact object s
  · cases h; exact refl s
  · obtain ⟨_,_,h⟩ := bind_some h
    cases h
    exact refl s

theorem Segment.test (h : s.test f op = some (ok,t)) : Segment s t := by
  cases op with
  | same | strict =>
    rw [World.test] at h
    obtain ⟨⟨_,_⟩,a,h⟩ := bind_some h
    obtain ⟨⟨_,_⟩,b,h⟩ := bind_some h
    cases h
    exact (eval a).trans (eval b)
  | truth =>
    rw [World.test] at h
    obtain ⟨⟨_,_⟩,input,h⟩ := bind_some h
    cases h
    exact eval input
  | typeError | isPromise =>
    rw [World.test] at h
    obtain ⟨⟨a,_⟩,input,h⟩ := bind_some h
    cases a with
    | scalar d => cases d <;> cases h <;> exact eval input
    | _ => cases h; exact eval input
  | sequence =>
    rw [World.test] at h
    obtain ⟨_,_,h⟩ := bind_some h
    cases h
    exact refl s

theorem Segment.verify (h : s.verify op = some t) : Segment s t := by
  unfold World.verify at h
  obtain ⟨⟨_,u⟩,step,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  cases h
  exact (test step).trans (check u true)

theorem Segment.receiver {who : Option Async.Value}
    (h : s.verifyReceiver who x = some t) : Segment s t := by
  cases who with
  | none => cases h
  | some a =>
    unfold World.verifyReceiver at h
    obtain ⟨⟨_,u⟩,step,h⟩ := bind_some h
    obtain ⟨_,_,h⟩ := bind_some h
    cases h
    exact (eval step).trans (check u true)

theorem Segment.append (h : s.append f x = some t) : Segment s t := by
  unfold World.append at h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨⟨a,u⟩,step,h⟩ := bind_some h
  cases h
  exact (eval step).trans (push u a)

theorem Segment.settle (h : s.settle id r = some t) : Segment s t := by
  unfold World.settle at h
  cases old : s.tasks.lookup id <;> rw [old] at h
  · cases h
  · rename_i p
    cases p with
    | settled => cases h
    | pending =>
      obtain ⟨_,step,h⟩ := bind_some h
      cases h
      exact ⟨(log s (.settle id r) rfl (fun _ => rfl)).effects,.settle step⟩

theorem Segment.listen {dest : Nat} {k : Tag} (h : s.listen id dest k = some t) :
    Segment s t := by
  unfold World.listen at h
  obtain ⟨_,step,h⟩ := bind_some h
  cases h
  exact ⟨(log s (.install id dest) rfl (fun _ => rfl)).effects,.subscribe step⟩

theorem Segment.defer (s : World) (id : Nat) (v : Async.Value) (m : Method) :
    Segment s (s.defer id v m) :=
  ⟨(log s (.deferred id v) rfl (fun _ => rfl)).effects,
    ⟨[deferredJob id v m],rfl,.unchanged (Nat.le_refl _) (fun _ _ => rfl)⟩⟩

theorem Segment.readThen (h : s.readThen id v = some t) : Segment s t := by
  unfold World.readThen at h
  have begin := log s (.get v) rfl (fun _ => rfl)
  cases prop : s.getThen v <;> rw [prop] at h
  · exact begin.trans (settle h)
  · obtain ⟨⟨_,_⟩,read,done⟩ := bind_some h
    exact (begin.trans (eval read)).trans (settle done)
  · cases h
    exact begin.trans (defer _ _ _ _)

theorem Segment.self (s : World) (id : Nat) : Segment s (s.newTypeError id) :=
  (log s (.self id s.nextObject) rfl (fun _ => rfl)).trans
    (object (s.log (.self id s.nextObject)))

theorem Segment.finish (h : s.finish id r = some t) : Segment s t := by
  cases r with
  | rejected => rw [World.finish] at h; exact settle h
  | fulfilled a =>
    cases a with
    | scalar => exact settle h
    | promise other =>
      by_cases same : Async.Value.promise other = .promise id
      · unfold World.finish at h
        rw [ite_eq_left same] at h
        exact (self s id).trans (settle h)
      · unfold World.finish at h
        rw [ite_eq_right same] at h
        exact readThen h
    | _ => exact readThen h

theorem Segment.attempt (h : s.attempt cap r = some t) : Segment s t := by
  unfold World.attempt at h
  cases used : s.claimed.contains cap.token <;> rw [used] at h
  · exact (claim (cap := cap) r used).trans (finish h)
  · cases h; exact refl s

theorem Segment.invoke {reject : Bool} (h : s.invoke cap reject x = some t) : Segment s t := by
  unfold World.invoke at h
  obtain ⟨⟨_,_⟩,input,h⟩ := bind_some h
  exact (eval input).trans (attempt h)

theorem Segment.calls {code : List Call} {who : Option Async.Value}
    (h : calls cap who s code = some t) : Segment s t := by
  induction code generalizing s with
  | nil => cases h; exact refl _
  | cons cmd rest ih =>
    cases cmd with
    | raise => rw [PromiseMethod.calls] at h; exact invoke h
    | save => rw [PromiseMethod.calls] at h; obtain ⟨_,a,b⟩ := bind_some h; exact (put a).trans (ih b)
    | test => rw [PromiseMethod.calls] at h; obtain ⟨_,a,b⟩ := bind_some h; exact (verify a).trans (ih b)
    | receiver => rw [PromiseMethod.calls] at h; obtain ⟨_,a,b⟩ := bind_some h; exact (receiver a).trans (ih b)
    | push => rw [PromiseMethod.calls] at h; obtain ⟨_,a,b⟩ := bind_some h; exact (append a).trans (ih b)
    | invoke => rw [PromiseMethod.calls] at h; obtain ⟨_,a,b⟩ := bind_some h; exact (invoke a).trans (ih b)

end JsProof.Test262.PromiseMethod
