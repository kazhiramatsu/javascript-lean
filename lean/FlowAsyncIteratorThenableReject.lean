import FlowAsyncIteratorThenableLaunch

/-! Synchronous adapter rejection closes a generator at its saved
continuation. The cleanup method's return object is never inspected.
The saved rejection drives the rest of the adapter request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThenableComposition
open AsyncIteratorThenable hiding store
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Objects Iteration
open GeneratorMeta (V)
open AsyncFromSync (Payload)
open Assign (lengthKey indexKey)
open IteratorCells.Id (source)
open Assignment.Closing (returnKey)

def finishGenerator (a : Active) (state : GeneratorControl.State) : Command :=
  fetch (Indexed.read a.heap source returnKey) fun
    | .object fn =>
      insist (decide (fn = returnMethod)) <| fetch (Producer.finish state) fun t =>
        .read fun s =>
          let u := AsyncIteratorThenable.store s
            {a with heap := {a.heap with nodes := t.memory.heap.nodes},route := .generated t}
          .write u (.write (replace u {u.extra.state with closed := s.extra.state.closed+1})
            (.done ()))
    | _ => .blocked "missing generator return"

theorem finishGenerator_eq (s : World) (a : Active) (g : GeneratorControl.State) :
    store (finishGenerator a g) s = closeGenerator s a g := by
  rw [finishGenerator,closeGenerator]
  apply store_lookup; intro fn
  cases fn with
  | object =>
    dsimp only
    rw [store_test]
    apply continue_eq; intro
    apply store_lookup; intro
    rfl
  | _ => rfl

theorem called_once {s t : World} {a : Active} {g : GeneratorControl.State}
    (run : Flow.Runs Flow.Linear.machine (finishGenerator a g) s () t) :
    Indexed.read a.heap source returnKey = some (.object returnMethod) ∧
    t.extra.state.closed = s.extra.state.closed+1 ∧
    ∃ u o i v, GeneratorControl.Invoked g Producer.leave (o,u) ∧
      o.output = .answer i v true ∧
      t.extra.state.current = some {a with
        heap := {a.heap with nodes := u.memory.heap.nodes},
        route := .generated u} :=
  call_once ((finishGenerator_eq _ _ _).symm.trans (Flow.Linear.store_iff.mp run))

def cleanupMethod : Plan AsyncFromSync.Method :=
  .read fun s => fetch s.extra.state.current fun a =>
    match a.route with
    | .element _ => .blocked "no synchronous iterator"
    | .iterator i _ => fetch (Indexed.read a.heap i returnKey) fun
      | .primitive .undef => .done .absent
      | _ => .blocked "expected absent return"
    | .generated g => (finishGenerator a g).bind fun _ => .done generatorEnd

theorem cleanupMethod_eq (s : World) : effect cleanupMethod s = close s := by
  rw [cleanupMethod,effect,close]
  apply Flow.Linear.lookup_eq; intro a
  cases a.route with
  | element => rfl
  | iterator =>
    dsimp only
    apply Flow.Linear.lookup_eq; intro x
    cases x with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | generated =>
    dsimp only
    rw [Flow.Linear.resume,finishGenerator_eq]; rfl

def reject (id : Nat) (reason : Payload) : Command :=
  cleanupMethod.bind fun m =>
    let step := AsyncIteratorThenable.failure m reason
    FromSyncComposition.drive id step.result step.events

theorem reject_eq (s : World) (id : Nat) (reason : Payload) :
    store (reject id reason) s = AsyncIteratorThenable.reject s id reason := by
  rw [reject,AsyncIteratorThenable.reject]
  apply store_on (cleanupMethod_eq _); intro m t
  exact FromSyncComposition.drive_eq _ _ _ _

end JsProof.Test262.AsyncIteratorThenableComposition
