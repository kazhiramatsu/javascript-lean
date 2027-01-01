import FlowAsyncIteratorCopyPull
import Test262AsyncIteratorProxyLoop

/-! Indexed definitions use the proxy, including its own-property
checks. On exhaustion the length setter precedes the then getter.
The latter receives the heap produced by the setter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorProxyComposition
open AsyncIteratorProxy
open AsyncIteratorCopy (World Ready Handler listen delivered success nextSync withHeap start plan convert)
open AsyncIteratorCopyComposition (Action)
open AsyncIteratorObserve (logId freshLog ArrayContents)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)

def prepare (p : Trial) (log : Objects.Object) : Flow.Linear.Query.Op (Context × Ready) :=
  fetch p.input.evaluate fun (v,s) =>
    fetch (AsyncIteratorCopy.route v (s.heap.setNode logId log)) fun (r,t) =>
      fetch (build t (ArrayFrom.args r.size) p.banner) fun (c,u) =>
        .done (c,⟨{s with heap := u},r,c.proxy⟩)

theorem prepare_eq (p : Trial) :
    Flow.Linear.Query.eval (prepare p freshLog) = p.prepare := by
  rw [prepare,Trial.prepare,Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨v,s⟩
  rw [Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨r,t⟩
  rw [Flow.Linear.Query.lookup]
  apply continue_eq; rintro ⟨c,u⟩
  rfl

def finish (c : Context) (k : Nat) : Action :=
  .read fun s => fetch (setLength c s.extra.ready.heap k) fun
    | (.normal true,h) => fetch (thenRead c h) fun
      | (.normal (.primitive .undef),t) => .write (withHeap s t) (settle 0 delivered)
      | _ => .blocked "unexpected then"
    | _ => .blocked "length assignment"

theorem finish_eq (c : Context) (s : World) (k : Nat) :
    store (finish c k) s = AsyncIteratorProxy.finish c s k := by
  rw [finish,store_read,AsyncIteratorProxy.finish]
  apply store_lookup; rintro ⟨out,h⟩
  cases out with
  | normal ok =>
    cases ok with
    | false => rfl
    | true =>
      apply store_lookup; rintro ⟨result,t⟩
      cases result with
      | normal v =>
        cases v with
        | primitive d =>
          cases d with
          | undef => exact FromSyncComposition.settle_eq _ _ _
          | _ => rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl

def pull (c : Context) (k : Nat) : Action :=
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
      else finish c k

theorem pull_eq (c : Context) (s : World) (k : Nat) : store (pull c k) s = AsyncIteratorProxy.pull c s k := by
  rw [pull,store_read,AsyncIteratorProxy.pull]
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
      exact finish_eq _ _ _

def write (c : Context) (k : Nat) (d : Datum) : Action :=
  .read fun s => fetch (indexWrite c s.extra.ready.heap k d) fun
    | (.normal true,h) => .write (withHeap s h) (pull c (k+1))
    | _ => .blocked "element definition"

theorem write_eq (c : Context) (s : World) (k : Nat) (d : Datum) :
    store (write c k d) s = AsyncIteratorProxy.write c s k d := by
  rw [write,store_read,AsyncIteratorProxy.write]
  apply store_lookup; rintro ⟨result,h⟩
  cases result with
  | normal ok => cases ok with
    | true => exact pull_eq _ _ _
    | false => rfl
  | _ => rfl

end JsProof.Test262.AsyncIteratorProxyComposition
