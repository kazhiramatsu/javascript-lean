import FlowAsyncIteratorThisCall

/-! Done, another scalar input, another write after fulfillment, or
validation of the completed promise. None of the rejected reactions
can be used to skip a mapper invocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThisComposition
open AsyncIteratorThis
open AsyncIteratorConstruct (Active World Event unit delivered)
open AsyncIteratorConstructComposition (Action ready pull write finish)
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
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def react (mode : Bool) (c : Loop) (src dst : Nat) (event : Event)
    (out : Async.Outcome) : Action :=
  .read fun s => fetch s.extra.state.current fun a =>
    match event with
    | .answer k => fetch (s.answer src out) fun
      | .item _ true => finish a dst k
      | .item v false => match v.value with
        | .scalar d => send mode c a dst k (.primitive d)
        | _ => .blocked "mapper input"
      | _ => .blocked "iterator reply"
    | .element k => insist (decide (out = unit)) (write a dst k .undef)
    | .verify _ [] => insist (decide (out = delivered src)) <|
        insist (a.exhausted && !a.heap.extra.bad) (settle dst unit)
    | _ => .blocked "unrelated iterator client"

theorem react_eq (mode : Bool) (c : Loop) (s : World) (src dst : Nat)
    (event : Event) (out : Async.Outcome) :
    store (react mode c src dst event out) s = step mode c s src dst event out := by
  rw [react,store_read,AsyncIteratorThis.step]
  apply store_lookup; intro a
  cases event with
  | answer k =>
    dsimp only
    apply store_lookup; intro reply
    cases reply with
    | reject => rfl
    | item v done =>
      cases done with
      | true => exact AsyncIteratorConstructComposition.finish_eq _ _ _ _
      | false =>
        dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        cases v.value with
        | scalar => exact send_eq _ _ _ _ _ _ _
        | _ => rfl
  | element k =>
    dsimp only
    rw [store_test,AsyncIteratorConstructComposition.write_eq]
  | verify x rest =>
    cases rest with
    | nil =>
      dsimp only
      rw [store_test,store_test,FromSyncComposition.settle_eq]
    | cons => rfl
  | _ => rfl

def ops (mode : Bool) (c : Loop) : FromAssertionComposition.Ops (model mode c) :=
  ⟨fun _ _ => .blocked "no subject",react mode c,.done (),
   fun _ _ _ => rfl,react_eq mode c,fun _ => rfl⟩

def initial : World := {extra := {state := {}}}

def launch (c : Loop) : Action :=
  let input := AsyncIteratorConstruct.Input.array c.values
  fetch (AsyncIteratorConstruct.acquire .intrinsic input) fun (way,h) =>
    fetch (AsyncIteratorConstruct.Builder.build .intrinsic h way.size []) fun r =>
      require (r.heap.nodes.length = 22) <|
        let a : Active := ⟨.intrinsic,way,r.id,extend r.heap,r.calls,false,false⟩
        allocate.bind fun main => allocate.bind fun dst =>
          .read fun t => .write (AsyncIteratorConstruct.store t a) <|
            (pull a dst 0).bind fun _ =>
              on dst main (.step (.verify ⟨input,[],false⟩ []))

theorem launch_eq (c : Loop) : store (launch c) initial = c.start := by
  rw [launch,Loop.start]
  dsimp only [AsyncIteratorConstruct.setup]
  rcases AsyncIteratorConstruct.acquire .intrinsic (.array c.values) with _|⟨way,h⟩
  · rfl
  dsimp only [fetch,Option.bind_eq_bind,Option.bind]
  cases AsyncIteratorConstruct.Builder.build .intrinsic h way.size [] with
  | none => rfl
  | some x =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind,pure]
    rw [store_require]
    apply continue_eq; intro
    rw [store_bind,FromSyncComposition.allocate_eq]
    dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate,initial]
    rw [store_bind,FromSyncComposition.allocate_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_read,store_write]
    apply store_after (AsyncIteratorConstructComposition.pull_eq _ _ _ _)
    intro
    exact FromAssertionComposition.wait_eq _ _ _ _

end JsProof.Test262.AsyncIteratorThisComposition
