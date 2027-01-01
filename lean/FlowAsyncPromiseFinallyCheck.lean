import FlowAsyncPromiseFinallyCreate
import FlowShortSeries

/-!
A failed check in the wrapper skips all subsequent checks. The newly
allocated error is the wrapper result, so delegation cannot construct
its usual child promise on that path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseFinallyComposition
open AsyncPromiseFinally
open PromiseMethod (World Job Pair)
open Async (Outcome)
open Flow.Linear (effect store expansion fetch insist)


def test (b : Bool) : Code (Option Outcome) :=
  .read fun s => .write (s.replace (s.world.check b)) <|
    if b then .done none else .read fun t =>
      .write (t.replace {t.world with nextObject := s.world.nextObject + 1})
        (.done (some (.rejected (.testError s.world.nextObject))))

def validate := Flow.ShortSeries.finish test Async.unitResult

theorem validate_eq (xs : List Bool) (s : State) :
    effect (validate xs) s = some ((verify s.world xs).1,s.replace (verify s.world xs).2) := by
  unfold validate
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    rw [Flow.ShortSeries.next]
    cases b with
    | false => rfl
    | true => exact ih (s.replace (s.world.check true))

theorem failed (xs : List Bool) (s : State) (bad : false ∈ xs) :
    ∃ t, Flow.VM.Trace expansion (Flow.VM.start (validate xs) s)
      (Flow.VM.start (.done (.rejected (.testError s.world.nextObject))) t) ∧
      t.world.host.checks = false ∧ t.allocations = s.allocations := by
  obtain ⟨rejected,checks⟩ := verify_error s.world xs bad
  refine ⟨s.replace (verify s.world xs).2,?_,checks,rfl⟩
  rw [Flow.Linear.trace_iff,validate_eq,rejected]

def enter (c : Call) : Code Application :=
  .read fun s => fetch (s.constructorOf c.source) fun family =>
    (construct family c.route.cause).bind fun _ =>
      (world.lift id (PromiseNative.listen c.source c.child.dest (c.route.target c.child))).bind
        fun _ => .done (.entered c.child)

theorem enter_eq (c : Call) (s : State) :
    effect (enter c) s = delegate s c := by
  rw [enter,effect,Flow.Linear.lookup,delegate]
  cases s.constructorOf c.source with
  | none => rfl
  | some family =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,construct_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,Flow.Linear.lift_store,PromiseNative.listen_eq]
    change (((constructPromise s family c.route.cause).world.listen c.source c.child.dest (c.route.target c.child)).map _ >>= _) = _
    cases (constructPromise s family c.route.cause).world.listen c.source c.child.dest
      (c.route.target c.child) <;> rfl

def applyResult (c : Call) : Outcome → Code Application
  | .rejected e => .done (.denied e)
  | .fulfilled _ => enter c

theorem apply_eq (c : Call) (r : Outcome) (s : State) :
    effect (applyResult c r) s = afterCheck s c r := by
  cases r with
  | rejected => rfl
  | fulfilled => exact enter_eq _ _

def wrap (f : File) (id : Nat) (route : Route) : Code Application :=
  .read fun s =>
    let c := makeCall f s id route
    fetch (checks f s c) fun xs =>
      (validate xs).bind fun result => .read fun t =>
        .write {t with calls := t.calls ++ [c]} (applyResult c result)

theorem wrap_eq (f : File) (id : Nat) (route : Route) (s : State) :
    effect (wrap f id route) s = register f s id route := by
  rw [wrap,effect,Flow.Linear.lookup,register]
  dsimp only
  cases checks f s (makeCall f s id route) with
  | none => rfl
  | some xs =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,validate_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [effect,effect,apply_eq]
    rfl

end JsProof.Test262.AsyncPromiseFinallyComposition
