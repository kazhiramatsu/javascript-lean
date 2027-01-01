import FlowAsyncIteratorNamesDrive

/-! The job processor is configured using the state reached by launch.
Only its final comparison is allowed to move the client into the
reported state. -/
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

def react (p : AsyncIteratorNames.Program) (src dst : Nat) (event : Event)
    (out : Async.Outcome) : Action :=
  match event with
  | .answer k =>
    .read fun s => fetch (s.answer src out) fun
      | .item _ true => done dst k
      | .item (.num n) false => accept p dst n k
      | _ => .blocked "expected numeric input"
  | .thenJob c => call p c src dst out
  | .projected k => add dst k out
  | .compare =>
    insist (decide (out = delivered)) <| .read fun s =>
      insist (check p s) <| .write (update s {state s with compared := true}) (settle dst unit)

theorem react_eq (p : AsyncIteratorNames.Program) (s : World) (src dst : Nat) (event : Event)
    (out : Async.Outcome) :
    store (react p src dst event out) s = AsyncIteratorNames.act p s src dst event out := by
  cases event with
  | answer k =>
    dsimp only [react,AsyncIteratorNames.act]
    rw [store_read]
    apply store_lookup; intro ans
    cases ans with
    | reject => rfl
    | item x b =>
      cases b with
      | true => exact done_eq _ _ _
      | false =>
        dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        cases x with
        | num => exact accept_eq _ _ _ _ _
        | _ => rfl
  | thenJob => exact call_eq _ _ _ _ _ _
  | projected => exact add_eq _ _ _ _
  | compare =>
    dsimp only [react,AsyncIteratorNames.act]
    rw [store_test,store_read,store_test,store_write,FromSyncComposition.settle_eq]

def ops (p : AsyncIteratorNames.Program) (s : World) :
    FromAssertionComposition.Ops (model p (state s)) :=
  ⟨fun _ _ => .blocked "no launch",react p,.done (),
    fun _ _ _ => rfl,react_eq p,fun _ => rfl⟩

def initial (data : AsyncIteratorNames.Trace) : World := {extra := {state := data}}

def launch : Action :=
  allocate.bind fun main => allocate.bind fun subject => (next subject 0).bind fun _ =>
    FromSyncComposition.notify subject main (.step .compare) .report

def setup (p : AsyncIteratorNames.Program) : Flow.Linear.Query.Op AsyncIteratorNames.Trace :=
  fetch (AsyncIteratorCopy.Input.array (p.values.map Cell.scalar) false).start fun r =>
    .done {ready := {r with heap := r.heap.setNode logId freshLog}}

theorem setup_eq (p : AsyncIteratorNames.Program) :
    Flow.Linear.Query.eval (setup p) = prepare p := by
  rw [setup,prepare]
  cases (AsyncIteratorCopy.Input.array (p.values.map Cell.scalar) false).start <;> rfl

theorem launch_eq (p : AsyncIteratorNames.Program) :
    FromSyncComposition.launchWith (setup p) initial launch = p.start := by
  rw [FromSyncComposition.launchWith,setup_eq,launch,Program.start]
  apply continue_eq; intro
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate,initial]
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  apply store_after (next_eq _ _ _); intro
  exact FromSyncComposition.notify_via _ _ _ _ _
    FromAssertionComposition.wait_eq FromAssertionComposition.attach_eq

end JsProof.Test262.AsyncIteratorNamesComposition
