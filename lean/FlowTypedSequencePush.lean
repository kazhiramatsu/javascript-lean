import FlowTypedSequenceBatch
import FlowLinearOptional
import ObjectIteratorAppend

/-! Push on the mapper's ordinary report array. The length read,
writability and capacity checks precede all indexed writes. The final
length update is a separate operation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSequencePlans
open Flow.Linear (Code machine expansion isolate isolate_iff)
open Flow.TypedSequence (Port Models tick drive bounded_iff exact_static)
open Flow (Runs)
open Flow.Events (compile)
open DataViewFlow (Trace)
open Objects.TypedArrays.Static (End Ops Context)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
variable {A B S : Type} {xs : List A} {op : A → Code Unit B} {expected : A → B}
open Objects (Heap)
open Objects.Arrays (lengthOf maxLength)
open Objects.Iteration
open Flow.Linear (fetch insist effect store store_fetch store_lookup store_then
  store_read store_write test continue_eq)
variable {h t : Heap S} {id n : Nat} {items : List Objects.Value}

def commit (change : Heap S → Option (Heap S)) : Code (Heap S) Unit :=
  .read fun h => fetch (change h) fun t => .write t (.done ())

theorem commit_store (change : Heap S → Option (Heap S)) (h : Heap S) :
    store (commit change) h = change h := by
  rw [commit,store_read]
  cases change h <;> rfl

def go (id : Nat) : Nat → List Objects.Value → Code (Heap S) Unit
  | n,[] => commit fun h => Collect.finish h id n
  | n,v::vs =>
    (commit (fun h => Collect.put h id n v)).bind fun _ => go id (n+1) vs

theorem go_store (id n : Nat) (items : List Objects.Value) (h : Heap S) :
    store (go id n items) h = Objects.Iteration.Append.go id h n items := by
  induction items generalizing h n with
  | nil => exact commit_store _ h
  | cons v vs ih =>
    rw [go,store_then,commit_store,Objects.Iteration.Append.go]
    exact continue_eq fun _ => ih _ _

def push (id : Nat) (items : List Objects.Value) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node id) fun o => fetch (lengthOf o) fun
    | (n,true) => insist (decide (n + items.length ≤ maxLength)) (go id n items)
    | (_,false) => .blocked "array length is read-only"

theorem push_store (id : Nat) (items : List Objects.Value) (h : Heap S) :
    store (push id items) h = Objects.Iteration.Append.push h id items := by
  rw [push,store_read,Objects.Iteration.Append.push]
  apply store_lookup
  intro o
  apply store_lookup
  rintro ⟨n,ok⟩
  cases ok with
  | false => rfl
  | true =>
    change store (insist (decide (n + items.length ≤ maxLength)) (go id n items)) h =
      ((guard (decide (n + items.length ≤ maxLength)) : Option Unit) >>= fun _ =>
        Objects.Iteration.Append.go id h n items)
    rw [insist]
    unfold guard
    cases decide (n + items.length ≤ maxLength) with
    | true => exact go_store _ _ _ _
    | false => rfl

theorem push_iff :
    Trace (push id items) h () t ↔ Objects.Iteration.Append.push h id items = some t := by
  rw [Trace,Flow.Linear.store_trace,push_store]

end JsProof.Test262.TypedSequencePlans
