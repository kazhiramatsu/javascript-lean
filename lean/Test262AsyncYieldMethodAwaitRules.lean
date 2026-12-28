import Test262AsyncYieldMethod
import Test262PromiseSpecTheorems
import Test262AsyncEdgeComplete

/-!
Delegate results are objects. Ordinary Await observes their then
property, including any heap effects. Delivering a non-final payload
does not perform this lookup on the payload itself.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldMethod
open Async (Outcome unitResult)

open GeneratorMeta (V key)

inductive Wait (s : State) (f : Nat) (job : Task) : V → State → Ops → Prop
  | primitive {x} : Wait s f job (.primitive x) s
      [.alloc,.settle f (.fulfilled (.scalar x)),.on f job]
  | object {id h} : normal (read s.heap id (key "then")) = some (.primitive .undef,h) →
      Wait s f job (.object id) {s with heap := h}
        [.alloc,.settle f (.fulfilled (.object id)),.on f job]

theorem wait_iff {s f x job t ops} : ordinaryAwait s f x job = some (t,ops) ↔ Wait s f job x t ops := by
  constructor
  · intro h
    cases x with
    | primitive => cases h; exact .primitive
    | symbol => cases h
    | object id =>
      rw [ordinaryAwait] at h
      obtain ⟨⟨v,mem⟩,read,h⟩ := AsyncEdge.bind_some h
      cases v with
      | primitive d =>
        cases d <;> cases h
        exact .object read
      | _ => cases h
  · intro h
    cases h with
    | primitive => rfl
    | object read =>
      rw [ordinaryAwait]
      dsimp only
      rw [read]
      rfl

inductive Rejection (s : State) (i : Nat) (e : V) : State → Ops → Prop
  | send {r} : native e = some r →
      Rejection s i e {s with replies := s.replies ++ [.failure e]} [.settle i (.rejected r)]

theorem reject_iff {s i e t ops} : reject s i e = some (t,ops) ↔ Rejection s i e t ops := by
  constructor
  · intro h
    obtain ⟨_,reason,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .send reason
  · rintro ⟨reason⟩
    rw [reject,reason]
    rfl

inductive Delivery (s : State) (i : Nat) (x : V) (done : Bool) : State → Ops → Prop
  | send : Delivery s i x done {s with replies := s.replies ++ [.item x done]}
      [.settle i (.fulfilled (packet s.replies.length))]

theorem resolve_iff {s i x done t ops} :
    resolve s i x done = some (t,ops) ↔ Delivery s i x done t ops := by
  constructor
  · intro h; cases h; exact .send
  · intro h; cases h; rfl

end JsProof.Test262.AsyncYieldMethod
