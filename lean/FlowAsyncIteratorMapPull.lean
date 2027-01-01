import FlowAsyncFromSelect
import FlowAsyncFromAssertJobs
import Test262AsyncIteratorMapPull

/-! A mapped copy reads the supplied element only after the preceding
write. Its native and delegated generators preserve their updated loop
cursor until the next job. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorMapComposition
open AsyncIteratorMap
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)

abbrev Action := Flow.Linear.Code World Unit

def schedule (dst : Nat) (k : Event) (n : Nat) : Action :=
  (FromSyncComposition.result (.fulfilled (scalar n))).bind fun id => on id dst (.step k)

theorem schedule_eq (s : World) (dst : Nat) (k : Event) (n : Nat) :
    store (schedule dst k n) s = defer s dst k n := by
  rw [schedule,defer]
  apply store_on (FromSyncComposition.result_eq _ _)
  intro; intro; exact FromAssertionComposition.wait_eq _ _ _ _

def finish (dst i : Nat) : Action :=
  .read fun s =>
    let r := (state s).ready
    fetch (ArrayFrom.arrayLength r.heap r.target i) fun
    | (.normal (),h) => fetch (Indexed.read h r.target thenKey) fun
      | .primitive .undef => .write (withHeap s h) (settle dst delivered)
      | _ => .blocked "unexpected then"
    | _ => .blocked "invalid length"

theorem finish_eq (s : World) (dst i : Nat) :
    store (finish dst i) s = AsyncIteratorMap.finish s dst i := by
  rw [finish,store_read,AsyncIteratorMap.finish]
  dsimp only
  apply store_lookup; rintro ⟨out,h⟩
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

def pull (dst k : Nat) : Action :=
  .read fun s =>
    let r := (state s).ready
    match r.way with
    | .indexed i n promises =>
      if k < n then
        fetch (Indexed.read r.heap i (indexKey k)) fun v =>
          fetch (AsyncIteratorCopy.convert promises v) fun
          | ⟨.num x,_⟩ => schedule dst (.fetched k x) x
          | _ => .blocked "expected numeric element"
      else finish dst k
    | .iterable fn g =>
      insist (decide (fn = IteratorCells.Id.next ∧ k < ArraySearch.limit)) <|
        fetch (g.advance s.phase r.heap) fun (op,h,gen) =>
          .write (withReady s {r with heap := h,way := .iterable fn gen})
            (FromSyncComposition.submitTo request op dst (.step (.answer k)))

theorem pull_eq (s : World) (dst k : Nat) : store (pull dst k) s = AsyncIteratorMap.pull s dst k := by
  rw [pull,store_read,AsyncIteratorMap.pull]
  dsimp only
  cases (state s).ready.way with
  | iterable =>
    dsimp only
    rw [store_test]
    apply continue_eq; intro
    apply store_lookup; rintro ⟨op,h,gen⟩
    exact FromSyncComposition.submitTo_eq _ _ _ _ _
  | indexed i n ps =>
    dsimp only
    by_cases lt : k < n
    · rw [ite_eq_left lt,ite_eq_left lt]
      apply store_lookup; intro
      apply store_lookup; rintro ⟨v,y⟩
      cases v with
      | num => exact schedule_eq _ _ _ _
      | _ => rfl
    · rw [ite_eq_right lt,ite_eq_right lt]
      exact finish_eq _ _ _

def write (dst k : Nat) (v : V) : Action :=
  .read fun s =>
    let r := (state s).ready
    fetch (ArrayFrom.arrayDefine r.heap r.target k v) fun
    | (.normal (),h) => .write (withHeap s h) (pull dst (k+1))
    | _ => .blocked "array refused item"

theorem write_eq (s : World) (dst k : Nat) (v : V) :
    store (write dst k v) s = AsyncIteratorMap.write s dst k v := by
  rw [write,store_read,AsyncIteratorMap.write]
  dsimp only
  apply store_lookup; rintro ⟨out,h⟩
  cases out with
  | normal => exact pull_eq _ _ _
  | _ => rfl

end JsProof.Test262.AsyncIteratorMapComposition
