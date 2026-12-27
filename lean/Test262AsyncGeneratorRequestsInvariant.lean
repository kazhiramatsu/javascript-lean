import Test262AsyncGeneratorRequestsStream

/-!
The delivered prefix followed by the waiting list always equals the request sequence. The proof covers arbitrary stream lengths, inputs, fresh identifiers and reentrant submissions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def Stream.Ordered (s : Stream) := s.buffer.Ordered

theorem initialized (p : Producer) : (initial p).Ordered := Buffer.Ordered.initial

theorem Stream.Ordered.enqueue {s : Stream} (h : s.Ordered) (id : Nat) :
    (s.enqueue id).Ordered := Buffer.Ordered.push h id

theorem Stream.Ordered.pump {s : Stream} (h : s.Ordered) (fresh : Nat) :
    (s.pump fresh).1.Ordered := by
  unfold Stream.pump
  cases s.buffer.pending with
  | nil => exact h
  | cons id tail =>
    cases s.code with
    | nil => exact Buffer.Ordered.close h
    | cons step code =>
      obtain ⟨slot,e⟩ := step
      cases e <;> exact h

theorem Stream.busy {s : Stream} (active : s.executing = true) (id : Nat) :
    s.submit id = (s.enqueue id,[.alloc]) := by
  rw [Stream.submit,active]
  rfl

theorem Stream.Ordered.submit {s : Stream} (h : s.Ordered) (id : Nat) :
    (s.submit id).1.Ordered := by
  unfold Stream.submit
  cases s.executing with
  | false => exact (h.enqueue id).pump _
  | true => exact h.enqueue _

theorem Stream.Ordered.resume {s t : Stream} (h : s.Ordered) {fresh request : Nat}
    {r : Async.Outcome} {ops : Ops} (ok : s.resume fresh request r = some (t,ops)) :
    t.Ordered := by
  unfold Stream.resume at ok
  obtain ⟨_,_,ok⟩ := AsyncEdge.bind_some ok
  cases pending : s.buffer.pending with
  | nil => rw [pending] at ok; cases ok
  | cons id tail =>
    rw [pending] at ok
    obtain ⟨_,same,ok⟩ := AsyncEdge.bind_some ok
    have eq : id = request := AsyncEdge.guard_true same
    subst request
    cases r with
    | rejected => cases ok
    | fulfilled v =>
      cases v with
      | object | testError | promise => cases ok
      | scalar x =>
        let state := {s with buffer := s.buffer.reply id (.item (.scalar x) false) tail}
        have next : (state.pump fresh).1 = t := congrArg Prod.fst (Option.some.inj ok)
        have ordered : state.Ordered := Buffer.Ordered.reply h pending _
        rw [← next]
        exact ordered.pump _

theorem Stream.Ordered.release {s : Stream} (h : s.Ordered) :
    s.release.1.Ordered := by
  unfold Stream.release
  cases s.resolver <;> exact h

theorem Stream.release_deferred {s : Stream} {id : Nat} (pending : s.resolver = some id) :
    s.release.1.counter = s.counter+1 ∧
    s.release.2 = [.settle id (.fulfilled (scalar (s.counter+1)))] := by
  rw [Stream.release,pending]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorRequests
