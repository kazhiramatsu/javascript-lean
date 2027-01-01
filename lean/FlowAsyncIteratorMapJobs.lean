import FlowAsyncIteratorMapResult
import Test262AsyncIteratorMapJobs

/-! The reserved promise is installed before the result capability is
allocated. The mapper and the output comparison then use the exact
client state established during launch. -/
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

def dispatch (src dst : Nat) (event : Event) (out : Async.Outcome) : Action :=
  match event with
  | .thenable i n => call i src dst n out
  | .answer k => respond src dst k out
  | .fetched k n =>
    match out with
    | .fulfilled v => mapValue dst k n v
    | _ => .blocked "unexpected indexed rejection"
  | .projected k x =>
    require (out = .fulfilled (scalar x)) (write dst k (ArrayFrom.index x))
  | .compare check =>
    require (out = delivered) <| .read fun s =>
      insist (check.matches s) <|
        .write (changeState s {state s with compared := true}) (settle dst unit)

theorem dispatch_eq (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    store (dispatch src dst event out) s = AsyncIteratorMap.step s src dst event out := by
  cases event with
  | thenable => exact call_eq _ _ _ _ _ _
  | answer => exact respond_eq _ _ _ _ _
  | fetched =>
    cases out with
    | fulfilled => exact mapValue_eq _ _ _ _ _
    | rejected => rfl
  | projected =>
    dsimp only [dispatch,AsyncIteratorMap.step]
    rw [store_require,write_eq]
  | compare =>
    dsimp only [dispatch,AsyncIteratorMap.step]
    rw [store_require,store_read,store_test,store_write,FromSyncComposition.settle_eq]

def ops (s : World) : FromAssertionComposition.Ops (model (state s)) :=
  ⟨fun _ _ => .blocked "no assertion launch",dispatch,.done (),
    fun _ _ _ => rfl,dispatch_eq,fun _ => rfl⟩

def reserve : AsyncIteratorMap.Input → Action
  | .wrapped =>
    .read fun s => fetch (Indexed.read (state s).ready.heap source thenKey) fun
      | .primitive .undef =>
        (FromSyncComposition.result contained).bind fun id => .read fun t =>
          .write (changeState t {state t with saved := some id}) (.done ())
      | _ => .blocked "wrapped source has then"
  | _ => .done ()

theorem reserve_eq (s : World) (input : AsyncIteratorMap.Input) :
    store (reserve input) s = AsyncIteratorMap.reserve s input := by
  cases input with
  | wrapped =>
    dsimp only [reserve,AsyncIteratorMap.reserve]
    rw [store_read]
    apply store_lookup; intro v
    cases v with
    | primitive d =>
      cases d with
      | undef =>
        dsimp only
        apply store_on (FromSyncComposition.result_eq _ _)
        intro id t; rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

def initial (p : AsyncIteratorMap.Program) (r : Ready) : World :=
  {extra := {state := ⟨r,p.mapper,none,0,false⟩}}

def launch (p : AsyncIteratorMap.Program) : Action :=
  allocate.bind fun main => (reserve p.input).bind fun _ =>
    allocate.bind fun subject => (pull subject 0).bind fun _ =>
      FromSyncComposition.notify subject main (.step (.compare p.check)) .report

def prepare (p : AsyncIteratorMap.Program) : Flow.Linear.Query.Op Ready :=
  fetch p.input.prepare .done

theorem launch_eq (p : AsyncIteratorMap.Program) :
    FromSyncComposition.launchWith (prepare p) (initial p) (launch p) = p.start := by
  rw [FromSyncComposition.launchWith,prepare,Flow.Linear.Query.read,launch,Program.start]
  apply continue_eq; intro
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate,initial]
  apply store_after (reserve_eq _ _); intro
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  apply store_after (pull_eq _ _ _); intro
  exact FromSyncComposition.notify_via _ _ _ _ _
    FromAssertionComposition.wait_eq FromAssertionComposition.attach_eq

end JsProof.Test262.AsyncIteratorMapComposition
