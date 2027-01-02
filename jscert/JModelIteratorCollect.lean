import FlowLinearOptional
import JModelIteratorReceipt
import ObjectIteratorCollect
import FlowTypedSequenceIteration

/-!
For the unmapped Array.from path a fresh own data property must be created before each subsequent iterator step. Length is finalized only after exhaustion. A failed move or insufficient budget blocks this positive profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorCollect
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
variable {S : Type}

open Assign (indexKey)
open Iteration.Collect (available)

def put (id : ObjectId) (n : Nat) (v : Objects.Value) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node id) fun old =>
    insist (available old n && (old.own (indexKey n)).isNone && decide (n < Arrays.maxLength)) <|
      fetch (Arrays.defineSlot old n true (indexKey n) (.fresh v)) fun obj =>
        .write (h.setNode id obj) (.done ())

theorem put_eq (id : ObjectId) (n : Nat) (v : Objects.Value) (h : Heap S) :
    store (put id n v) h = Iteration.Collect.put h id n v := by
  rw [put,store_read,store_fetch,Iteration.Collect.put]
  apply continue_eq
  intro obj
  rw [store_test,store_fetch]
  rfl

theorem written {id n v} {h t : Heap S} (ran : Ends (put id n v) h () t) :
    ∃ obj, t.node id = some obj ∧ obj.own (indexKey n) = some (.fresh v) ∧
      Arrays.lengthOf obj = some (n+1,true) ∧ t.extra = h.extra :=
  Iteration.Collect.written ((put_eq _ _ _ _).symm.trans (store_iff.mp (relation.mp ran)))

def finish (id : ObjectId) (n : Nat) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node id) fun obj =>
    insist (available obj n) <| .write (h.setNode id (Arrays.withLength obj n true)) (.done ())

theorem finish_eq (id : ObjectId) (n : Nat) (h : Heap S) :
    store (finish id n) h = Iteration.Collect.finish h id n := by
  rw [finish,store_read,store_fetch,Iteration.Collect.finish]
  apply continue_eq
  intro obj
  rw [store_test]
  rfl

def fill (ops : Hooks S) (r : Record) (id : ObjectId) : Nat → Nat → Code (Heap S) Unit
  | 0,_ => .blocked "insufficient array collection budget"
  | fuel+1,k =>
    insist (decide (k < 9007199254740991)) <|
    (Flow.TypedSequence.advance ops r).bind fun
      | .failed .. => .blocked "array collection stopped at a failed step"
      | .exhausted => finish id k
      | .item v => (put id k v).bind fun _ => fill ops r id fuel (k+1)

theorem fill_eq (ops : Hooks S) (r : Record) (id fuel k : Nat) (h : Heap S) :
    store (fill ops r id fuel k) h = Iteration.Collect.fill ops r id fuel h k := by
  induction fuel generalizing h k with
  | zero => rfl
  | succ fuel ih =>
    rw [fill,store_test,store_bind,Flow.TypedSequence.advance_effect,Iteration.Collect.fill]
    apply continue_eq
    rintro ⟨⟩
    apply continue_eq
    rintro ⟨move,t⟩
    cases move with
    | failed => rfl
    | exhausted => exact finish_eq id k t
    | item v =>
      dsimp only
      rw [store_then,put_eq]
      apply continue_eq
      exact ih _

theorem fill_iff {ops : Hooks S} {r : Record} {id fuel k : Nat} {h t : Heap S} :
    Ends (fill ops r id fuel k) h () t ↔
      ∃ n, n ≤ fuel ∧ Iteration.Collect.Fills ops r id h k n t := by
  rw [relation,store_iff,fill_eq,Iteration.Collect.fill_iff]

end JsProof.JSCert.Registered.IteratorCollect
