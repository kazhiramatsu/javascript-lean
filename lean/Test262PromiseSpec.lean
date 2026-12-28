import Test262AsyncEdgeQueue

/-!
A relational semantics for native Promise commands and the reaction queue.
The command language excludes unresolved thenables and handlers that run
arbitrary host code. Client data can include heaps, errors and observations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

/-- The store has no layout or insertion order. An event loop only
knows whether each promise remains unhandled at its checkpoint. -/
structure Machine (K : Type) where
  fresh : Nat := 0
  slot : Nat → Option (Promise K) := fun _ => none
  queue : List (Job K) := []
  tracked : Nat → Prop := fun _ => False

abbrev Command := AsyncEdge.Op

def Machine.write (m : Machine K) (i : Nat) (p : Promise K) : Machine K :=
  { m with slot := fun j => if j = i then some p else m.slot j }

/-- The command rules use neither a concrete promise table nor the
executable implementations of subscription, settlement or scheduling. -/
inductive Action : Machine K → Command K → Machine K → Prop
  | create (m : Machine K) :
      Action m .alloc {m.write m.fresh (.pending []) with fresh := m.fresh + 1}
  | watch {m : Machine K} {i ks} (pending : m.slot i = some (.pending ks)) (k : K) :
      Action m (.on i k) (m.write i (.pending (ks ++ [k])))
  | ready {m : Machine K} {i r} (settled : m.slot i = some (.settled r)) (k : K) :
      Action m (.on i k) {m with
        queue := m.queue ++ [(k,r)]
        tracked := fun j => j ≠ i ∧ m.tracked j}
  | first {m : Machine K} {i ks r} (pending : m.slot i = some (.pending ks))
      (admitted : r.supported = true) :
      Action m (.settle i r) {m.write i (.settled r) with
        queue := m.queue ++ ks.map (fun k => (k,r))
        tracked := fun j => (j = i ∧ r.isRejection = true ∧ ks = []) ∨ m.tracked j}
  | repeated {m : Machine K} {i r} (settled : m.slot i = some (.settled r)) (later : Outcome) :
      Action m (.settle i later) m

inductive Segment : Machine K → List (Command K) → Machine K → Prop
  | nil (m : Machine K) : Segment m [] m
  | cons {m n u op ops} : Action m op n → Segment n ops u → Segment m (op::ops) u

/-- The host program specifies the initial synchronous segment, the
code of a callback, and a final condition on the client store. -/
structure Client (K D : Type) where
  start : D → List (Command K) → Prop
  react : Nat → D → Job K → D → List (Command K) → Prop
  accept : D → Prop

/-- A finite derivation may finish only with an empty queue. The handler
consumes the oldest job and its commands run before the next dequeue. -/
inductive Drain (c : Client K D) :
    D → Machine K → List (Job K) → D → Machine K → Prop
  | idle {x m} : m.queue = [] → Drain c x m [] x m
  | next {x m j js y ops n history z u} :
      m.queue = j :: js → c.react m.fresh x j y ops →
      Segment {m with queue := js} ops n →
      Drain c y n history z u → Drain c x m (j :: history) z u

def Evaluate (c : Client K D) (jobs : List (Job K)) (z : D) (u : Machine K) : Prop :=
  ∃ x ops m, c.start x ops ∧ Segment {} ops m ∧ Drain c x m jobs z u

def Conforms (c : Client K D) (jobs : List (Job K)) : Prop :=
  ∃ z u, Evaluate c jobs z u ∧ c.accept z ∧ ∀ i, ¬ u.tracked i

end JsProof.Test262.PromiseSpec
