import FlowAsyncIteratorMapPull
import Test262AsyncIteratorMapCallbackLaws

/-! Mapping may adopt a returned promise or schedule then on an
allocated receiver. The invocation counter is changed only in the
second path's callback job. -/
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

def adopt (dst k n : Nat) : Action :=
  allocate.bind fun outer =>
    (FromSyncComposition.result (.fulfilled (scalar n))).bind fun inner =>
      .read fun t => .write (AsyncIteratorReject.Assertion.establish t inner outer)
        (on outer dst (.step (.projected k n)))

theorem adopt_eq (s : World) (dst k n : Nat) :
    store (adopt dst k n) s = AsyncIteratorMap.adopt s dst k n := by
  rw [adopt,store_bind,FromSyncComposition.allocate_eq,AsyncIteratorMap.adopt]
  dsimp only [AsyncIteratorReject.Assertion.allocate,Option.bind_eq_bind,Option.bind]
  apply store_on (FromSyncComposition.result_eq _ _); intro inner t
  exact FromAssertionComposition.wait_eq _ _ _ _

def call (receiver fn id n : Nat) (out : Async.Outcome) : Action :=
  insist (decide (out = unit ∧ fn = method)) <| .read fun s =>
    fetch ((state s).ready.heap.node receiver) fun obj =>
      insist (decide (obj.own thenKey = some (.fresh (.object method)))) <|
        .write (changeState s {state s with count := (state s).count+1})
          (settle id (.fulfilled (scalar n)))

theorem call_eq (s : World) (receiver fn id n : Nat) (out : Async.Outcome) :
    store (call receiver fn id n out) s = invoke s receiver fn id n out := by
  rw [call,store_test,invoke]
  apply continue_eq; intro
  rw [store_read]
  apply store_lookup; intro
  rw [store_test,store_write,FromSyncComposition.settle_eq]

def install (id n : Nat) : Action :=
  .read fun s =>
    let (i,h) := (state s).ready.heap.allocate callback
    fetch (Indexed.read h i thenKey) fun
    | .object fn =>
      let t := withHeap s h
      let job : Job := (.client fn id (.step (.thenable i n)),unit)
      .write t (.write {t with tasks := {t.tasks with queue := t.tasks.queue ++ [job]}} (.done ()))
    | _ => .blocked "then was not callable"

theorem install_eq (s : World) (id n : Nat) :
    store (install id n) s = AsyncIteratorMap.install s id n := by
  rw [install,store_read,AsyncIteratorMap.install]
  dsimp only
  apply store_lookup; intro v
  cases v <;> rfl

def capture (dst k n : Nat) : Action :=
  allocate.bind fun id => (install id n).bind fun _ => on id dst (.step (.projected k n))

theorem capture_eq (s : World) (dst k n : Nat) :
    store (capture dst k n) s = AsyncIteratorMap.capture s dst k n := by
  rw [capture,store_bind,FromSyncComposition.allocate_eq,AsyncIteratorMap.capture]
  dsimp only [AsyncIteratorReject.Assertion.allocate,Option.bind_eq_bind,Option.bind]
  apply store_after (install_eq _ _ _)
  intro; exact FromAssertionComposition.wait_eq _ _ _ _

theorem delayed (s : World) (dst k n : Nat) :
    let id := s.tasks.fresh
    let receiver := (state s).ready.heap.nodes.length
    ∃ t, Flow.Runs Flow.Linear.machine (capture dst k n) s () t ∧ (state t).count = (state s).count ∧
      (state s).ready.heap.node receiver = none ∧
      (state t).ready.heap.node receiver = some callback ∧
      t.tasks.queue = s.tasks.queue ++ [(.client method id (.step (.thenable receiver n)),unit)] ∧
      t.tasks.lookup id = some (.pending [.client id dst (.step (.projected k n))]) := by
  obtain ⟨t,ran,rest⟩ := first_thenable s dst k n
  exact ⟨t,Flow.Linear.store_iff.mpr ((capture_eq _ _ _ _).trans ran),rest⟩

end JsProof.Test262.AsyncIteratorMapComposition
