import FlowAsyncFromArrayInput

/-! The input may carry edits, but initialization always captures the
iterator method or indexed length before the first asynchronous pause. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorCopyComposition
open AsyncIteratorCopy
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)

abbrev Action := FromArrayComposition.Plan ClientState

def prepare (x : AsyncIteratorCopy.Input) : Flow.Linear.Query.Op Ready :=
  fetch x.evaluate fun (v,s) =>
    fetch (route v s.heap) fun (r,t) =>
      fetch (IteratorCells.arrayTarget t r.size) fun
        | (.normal i,u) => .done ⟨{s with heap := u},r,i⟩
        | _ => .blocked "array construction failed"

theorem prepare_eq (x : AsyncIteratorCopy.Input) : Flow.Linear.Query.eval (prepare x) = x.start := by
  rw [prepare,Input.start,Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨v,s⟩
  rw [Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨r,t⟩
  rw [Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨out,u⟩
  cases out <;> rfl

def target : FromArrayComposition.Destination ClientState :=
  ⟨fun s => s.extra.ready.heap,fun s => s.extra.ready.target,withHeap⟩

def finish (k : Nat) : Action :=
  FromArrayComposition.finish target k fun s h => .write (withHeap s h) (settle 0 delivered)

theorem finish_eq (s : World) (k : Nat) : store (finish k) s = AsyncIteratorCopy.finish s k := by
  rw [finish,FromArrayComposition.finish_eq,AsyncIteratorCopy.finish]
  dsimp only [target]
  apply continue_eq; rintro ⟨out,h⟩
  cases out with
  | normal => exact FromSyncComposition.settle_eq _ _ _
  | _ => rfl

def pull (k : Nat) : Action :=
  .read fun s =>
    let r := s.extra.ready
    match r.route with
    | .sync i fn =>
      require (k < ArraySearch.limit) <|
        fetch (nextSync r.heap i fn r.promises) fun (done,x,h) =>
          .write (withHeap s h) (FromArrayComposition.submit k (plan x done))
    | .indexed i n =>
      if k < n then
        fetch (Indexed.read r.heap i (indexKey k)) fun v =>
          fetch (convert r.promises v) (FromArrayComposition.queued k)
      else finish k

theorem pull_eq (s : World) (k : Nat) : store (pull k) s = AsyncIteratorCopy.pull s k := by
  rw [pull,store_read,AsyncIteratorCopy.pull]
  dsimp only
  cases s.extra.ready.route with
  | sync =>
    dsimp only
    rw [store_require]
    apply continue_eq; intro
    apply store_lookup; rintro ⟨done,x,h⟩
    exact FromArrayComposition.submit_eq _ _ _
  | indexed i n =>
    dsimp only
    by_cases lt : k < n
    · rw [ite_eq_left lt,ite_eq_left lt]
      apply store_lookup; intro
      apply store_lookup; intro
      exact FromArrayComposition.queued_eq _ _ _
    · rw [ite_eq_right lt,ite_eq_right lt]
      exact finish_eq _ _

def write (k : Nat) (d : Datum) : Action := FromArrayComposition.write target k d pull

theorem write_eq (s : World) (k : Nat) (d : Datum) : store (write k d) s = writeNext s k d :=
  FromArrayComposition.write_eq target s k d pull pull_eq

end JsProof.Test262.AsyncIteratorCopyComposition
