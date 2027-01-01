import FlowAsyncFromArrayInput
import Test262AsyncIteratorObserveJobs

/-! Generator pulls retain the captured next method and updated cursor.
Indexed pulls carry the event log from reading the source to the point
at which the validated item is queued. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorObserveComposition
open AsyncIteratorObserve
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open AsyncIteratorCopy (Handler delivered success)

abbrev Action := FromArrayComposition.Plan ClientState

def prepare (x : Subject) : Flow.Linear.Query.Op Ready :=
  fetch (AsyncIteratorObserve.select x x.initial.heap) fun (r,t) =>
    fetch (IteratorCells.arrayTarget t r.size) fun
      | (.normal i,u) => .done ⟨{x.initial with heap := u},i,r⟩
      | _ => .blocked "array construction failed"

theorem prepare_eq (x : Subject) : Flow.Linear.Query.eval (prepare x) = x.prepare := by
  rw [prepare,Subject.prepare,Flow.Linear.Query.lookup]
  dsimp only
  apply continue_eq; rintro ⟨r,t⟩
  rw [Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨out,u⟩
  cases out <;> rfl

def target : FromArrayComposition.Destination ClientState :=
  ⟨fun s => s.extra.ready.heap,fun s => s.extra.ready.target,withHeap⟩

def finish (k : Nat) : Action :=
  FromArrayComposition.finish target k fun s h =>
    fetch (Indexed.read h s.extra.ready.target (GeneratorMeta.key "then")) fun
    | .primitive .undef => .write (withHeap s h) (settle 0 delivered)
    | _ => .blocked "unexpected then"

theorem finish_eq (s : World) (k : Nat) : store (finish k) s = AsyncIteratorObserve.finish s k := by
  rw [finish,FromArrayComposition.finish_eq,AsyncIteratorObserve.finish]
  dsimp only [target]
  apply continue_eq; rintro ⟨out,h⟩
  cases out with
  | normal =>
    dsimp only
    apply store_lookup; intro v
    cases v with
    | primitive d =>
      cases d with
      | undef => exact FromSyncComposition.settle_eq _ _ _
      | _ => rfl
    | _ => rfl
  | _ => rfl

def pull (x : Subject) (k : Nat) : Action :=
  .read fun s =>
    let r := s.extra.ready
    match r.way with
    | .iterating direct g id fn c =>
      insist (decide (k < ArraySearch.limit ∧ id = generatorId ∧ fn = IteratorCells.Id.next)) <|
        fetch (AsyncIteratorObserve.step direct g c s.phase) fun (op,after) =>
          .write (withReady s {r with way := .iterating direct g id fn after}) <|
            FromArrayComposition.submit k op
    | .indexed n =>
      if k < n then
        fetch (read x r.heap (indexKey k)) fun (v,h) =>
          .write (withHeap s h) <|
            fetch (AsyncIteratorCopy.convert r.promises v) (FromArrayComposition.queued k)
      else finish k

theorem pull_eq (x : Subject) (s : World) (k : Nat) :
    store (pull x k) s = AsyncIteratorObserve.pull x s k := by
  rw [pull,store_read,AsyncIteratorObserve.pull]
  dsimp only
  cases s.extra.ready.way with
  | iterating =>
    dsimp only
    rw [store_test]
    apply continue_eq; intro
    apply store_lookup; rintro ⟨op,after⟩
    exact FromArrayComposition.submit_eq _ _ _
  | indexed n =>
    dsimp only
    by_cases lt : k < n
    · rw [ite_eq_left lt,ite_eq_left lt]
      apply store_lookup; rintro ⟨v,h⟩
      rw [store_write]
      apply store_lookup; intro
      exact FromArrayComposition.queued_eq _ _ _
    · rw [ite_eq_right lt,ite_eq_right lt]
      exact finish_eq _ _

def write (x : Subject) (k : Nat) (d : Datum) : Action :=
  FromArrayComposition.write target k d (pull x)

theorem write_eq (x : Subject) (s : World) (k : Nat) (d : Datum) :
    store (write x k d) s = AsyncIteratorObserve.write x s k d :=
  FromArrayComposition.write_eq target s k d (pull x) (pull_eq x)

end JsProof.Test262.AsyncIteratorObserveComposition
