import FlowAsyncIteratorCloseExit

/-! A mapper rejection is a later job, whereas a synchronous throw
initiates closing in the same job. The close handler guards against a
missing active iterator before dispatching any branch. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorCloseComposition
open AsyncIteratorClose
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq require store_require)
open AsyncIteratorReject.Assertion (Constructor)
open FromSyncComposition (settle on allocate settledOn submitTo)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (root source)
open Assignment.Closing (returnKey)
open Keyed.Constructor (doneKey valueKey)
open AsyncIteratorCopy (Item)
open GeneratorMeta (V)

def react (src dst : Nat) (event : Event) (out : Async.Outcome) : Action :=
  .read fun s => fetch s.extra.state.current fun a =>
    match event with
    | .asyncNext id => fetch (receive a.heap id out) (invoke dst a)
    | .syncNext =>
      fetch (s.answer src out) fun
        | .item p false =>
          match p.value with
          | .scalar d => invoke dst a (.primitive d)
          | _ => .blocked "non-scalar result"
        | _ => .blocked "no item"
    | .mapFailed ctor => require (out = ctor.failure dst) (leave dst a ctor)
    | .closed ctor => preserve dst (ctor.reason dst) out
    | .tick _ | .mark => .blocked "unexpected timing job"

theorem react_eq (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    store (react src dst event out) s = AsyncIteratorClose.resume s src dst event out := by
  rw [react,store_read,store_fetch,AsyncIteratorClose.resume]
  cases s.extra.state.current with
  | none => rfl
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases event with
    | tick | mark => rfl
    | closed => exact preserve_eq _ _ _ _
    | mapFailed =>
      dsimp only
      rw [store_require,leave_eq]; rfl
    | asyncNext id =>
      dsimp only
      rw [store_fetch]
      cases receive a.heap id out with
      | none => rfl
      | some => exact invoke_eq _ _ _ _
    | syncNext =>
      dsimp only
      rw [store_fetch]
      cases s.answer src out with
      | none => rfl
      | some x =>
        cases x with
        | item p b =>
          cases b with
          | true => rfl
          | false =>
            dsimp only [Option.bind_eq_bind,Option.bind]
            cases p.value with
            | scalar => exact invoke_eq _ _ _ _
            | _ => rfl
        | _ => rfl

def observe : Action :=
  .read fun s => fetch s.extra.state.current fun a =>
    insist (s.extra.state.resumed && !s.extra.state.observed) <|
      let required := match a.attempt.source with | .custom _ => 1 | _ => 0
      insist (decide (s.extra.state.closes = required)) <|
        .write (replace s {s.extra.state with observed := true}) (.done ())

theorem observe_eq (s : World) : store observe s = after s := by
  rw [observe,store_read,store_fetch,after]
  dsimp only
  cases s.extra.state.current with
  | none => rfl
  | some =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_test,store_test]; rfl

def ops : FromAssertionComposition.Ops model :=
  ⟨launch,react,observe,launch_eq,react_eq,observe_eq⟩

end JsProof.Test262.AsyncIteratorCloseComposition
