import FlowAsyncIteratorNamesRegister

/-! A successful projection writes one element before another pull.
Exhaustion writes the final length then checks thenability of the array
before settling its result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorNamesComposition
open AsyncIteratorNames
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
open AsyncIteratorObserve (checkArray logId freshLog)
open AsyncIteratorMap (scalar multiply delivered)
open AsyncIteratorReject.Assertion (unit)
open AsyncIteratorCopy (Cell)

def next (dst k : Nat) : Action :=
  require (k < ArraySearch.limit) <| .read fun s =>
    let r := (state s).ready
    match r.route with
    | .sync i fn =>
      fetch (AsyncIteratorCopy.nextSync r.heap i fn r.promises) fun (done,x,h) =>
        .write (withHeap s h) <|
          (FromSyncComposition.submit request (AsyncIteratorCopy.plan x done)).bind fun id =>
            on id dst (.step (.answer k))
    | _ => .blocked "expected sync route"

theorem next_eq (s : World) (dst k : Nat) :
    store (next dst k) s = AsyncIteratorNames.pull s dst k := by
  rw [next,store_require,AsyncIteratorNames.pull]
  apply continue_eq; intro
  rw [store_read]
  dsimp only
  cases (state s).ready.route with
  | sync =>
    apply store_lookup; rintro ⟨done,x,h⟩
    dsimp only
    rw [store_write]
    apply store_on (FromSyncComposition.submit_eq _ _ _); intro id t
    exact FromAssertionComposition.wait_eq _ _ _ _
  | indexed => rfl

def done (dst k : Nat) : Action :=
  .read fun s =>
    let r := (state s).ready
    fetch (ArrayFrom.arrayLength r.heap r.target k) fun
    | (.normal (),h) => fetch (Indexed.read h r.target thenKey) fun
      | .primitive .undef => .write (withHeap s h) (settle dst delivered)
      | _ => .blocked "unexpected then"
    | _ => .blocked "length update"

theorem done_eq (s : World) (dst k : Nat) :
    store (done dst k) s = finish s dst k := by
  rw [done,store_read,AsyncIteratorNames.finish]
  dsimp only
  apply store_lookup; rintro ⟨result,h⟩
  cases result with
  | normal u =>
    cases u
    apply store_lookup; intro x
    cases x with
    | primitive d =>
      cases d with
      | undef => exact FromSyncComposition.settle_eq _ _ _
      | _ => rfl
    | _ => rfl
  | _ => rfl

def add (dst k : Nat) (out : Async.Outcome) : Action :=
  match out with
  | .fulfilled (.scalar d) => .read fun s =>
    let r := (state s).ready
    fetch (ArrayFrom.arrayDefine r.heap r.target k (.primitive d)) fun
    | (.normal (),h) => .write (withHeap s h) (next dst (k+1))
    | _ => .blocked "element update"
  | _ => .blocked "projection failure"

theorem add_eq (s : World) (dst k : Nat) (out : Async.Outcome) :
    store (add dst k out) s = AsyncIteratorNames.write s dst k out := by
  cases out with
  | rejected => rfl
  | fulfilled v =>
    cases v with
    | scalar d =>
      dsimp only [add,AsyncIteratorNames.write]
      rw [store_read]
      apply store_lookup; rintro ⟨result,h⟩
      cases result with
      | normal u => cases u; exact next_eq _ _ _
      | _ => rfl
    | _ => rfl

end JsProof.Test262.AsyncIteratorNamesComposition
