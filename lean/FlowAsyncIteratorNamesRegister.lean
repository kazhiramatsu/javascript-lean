import FlowAsyncFromSelect
import FlowAsyncFromAssertJobs
import FlowLinearOptional
import FlowLinearChange
import Test262AsyncIteratorNamesJobs

/-! Creating an indexed thenable, reading its proxy's method and
installing the listener all precede the actual method call. -/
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

abbrev Action := Flow.Linear.Code World Unit

def schedule (c : Context) (fn dst : Nat) : Action :=
  allocate.bind fun id => .read fun t => .write (enqueue t c fn id)
    (on id dst (.step (.projected c.index)))

theorem schedule_eq (s : World) (c : Context) (fn dst : Nat) :
    store (schedule c fn dst) s = register s c fn dst := by
  rw [schedule,store_bind,FromSyncComposition.allocate_eq,register]
  exact FromAssertionComposition.wait_eq _ _ _ _

def createThenable (p : AsyncIteratorNames.Program) (x k : Nat) :
    Flow.Linear.Code World (Context × Memory) :=
  .read fun s => fetch (log (state s).ready.heap p.mapping) fun h =>
    fetch (title k) fun name => .done (create name x k h)

theorem createThenable_eq (p : AsyncIteratorNames.Program) (x k : Nat) (s : World) :
    effect (createThenable p x k) s =
      (mapping (state s).ready.heap p.mapping x k).map (fun r => (r,s)) := by
  rw [createThenable,effect,mapping]
  cases log (state s).ready.heap p.mapping with
  | none => rfl
  | some => cases title k <;> rfl

def accept (p : AsyncIteratorNames.Program) (dst x k : Nat) : Action :=
  (createThenable p x k).bind fun (c,h) => fetch (getThen c h) fun
    | (.normal (.object fn),t) =>
      insist (decide (fn = c.method)) <| .read fun s =>
        let u := withHeap s t
        .write (update u {state u with requests := (state u).requests ++ [k]}) (schedule c fn dst)
    | _ => .blocked "expected thenable method"

theorem accept_eq (p : AsyncIteratorNames.Program) (s : World) (dst x k : Nat) :
    store (accept p dst x k) s = capture s p dst x k := by
  rw [accept,store_bind,createThenable_eq,capture]
  rcases mapping (state s).ready.heap p.mapping x k with _|⟨c,h⟩
  · rfl
  dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
  apply store_lookup; rintro ⟨out,t⟩
  cases out with
  | normal v =>
    cases v with
    | object =>
      dsimp only
      rw [store_test]
      apply continue_eq; intro
      exact schedule_eq _ _ _ _
    | _ => rfl
  | _ => rfl

theorem queued {p : AsyncIteratorNames.Program} {s t : World} {dst x k : Nat}
    (run : Flow.Runs Flow.Linear.machine (accept p dst x k) s () t) :
    let id := s.tasks.fresh
    ∃ c h u, mapping (state s).ready.heap p.mapping x k = some (c,h) ∧
      getThen c h = some (.normal (.object c.method),u) ∧
      t.tasks.queue = s.tasks.queue ++ [(.client c.method id (.step (.thenJob c)),unit)] ∧
      t.tasks.lookup id = some (.pending [.client id dst (.step (.projected k))]) ∧
      (state t).ready.heap = u ∧ (state t).requests = (state s).requests ++ [k] ∧
      (state t).completions = (state s).completions := by
  rw [Flow.Linear.store_iff,accept_eq] at run
  exact scheduled run

def call (p : AsyncIteratorNames.Program) (c : Context) (fn dst : Nat)
    (out : Async.Outcome) : Action :=
  insist (decide (out = unit ∧ fn = c.method)) <| .read fun s =>
    fetch (log (state s).ready.heap c.callName) fun h =>
      fetch (multiply c.argument p.factor (scalar c.argument)) fun n =>
        let t := withHeap s h
        .write (update t {state t with completions := (state t).completions ++ [c.index]})
          (settle dst (.fulfilled (scalar n)))

theorem call_eq (p : AsyncIteratorNames.Program) (s : World) (c : Context) (fn dst : Nat)
    (out : Async.Outcome) : store (call p c fn dst out) s = invoke p s c fn dst out := by
  rw [call,store_test,AsyncIteratorNames.invoke]
  apply continue_eq; intro
  rw [store_read]
  apply store_lookup; intro
  apply store_lookup; intro
  exact FromSyncComposition.settle_eq _ _ _

end JsProof.Test262.AsyncIteratorNamesComposition
