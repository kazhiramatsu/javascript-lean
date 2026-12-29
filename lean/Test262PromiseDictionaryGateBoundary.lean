import Test262PromiseDictionaryGateRead
import Test262PromiseExecutorConstructor
import Test262PromiseTryAbrupt

/-!
NewPromiseCapability is the shared synchronous prefix of both draft methods. A malformed capability has no path to GetPromiseResolve, even if resolve is a poison accessor. If both callbacks are valid, the getter throws during a different phase, the empty reject callback consumes that exception and the owner returns normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseExecutor (Body runBody inputs marks Ready Failure Evaluate Boundary)

inductive Delivery where
  | syncTypeError (why : Failure)
  | consumedGetterError
  deriving Repr, DecidableEq

def gate (b : Body) : Delivery :=
  match (runBody {} b).error with
  | some f => .syncTypeError f
  | none => .consumedGetterError

def permitsLookup (b : Body) : Bool :=
  match gate b with
  | .syncTypeError _ => false
  | .consumedGetterError => true

theorem before_lookup (b : Body) :
    permitsLookup b = true ↔ Ready (inputs b) := by
  rw [← PromiseExecutor.accepts,permitsLookup,gate]
  cases (runBody {} b).error <;> constructor <;> intro h <;> cases h <;> rfl

def Checkpoint.check (c : Checkpoint) :=
  !permitsLookup c.body && decide ((runBody {} c.body).state.checkpoint = c.expected)

structure Blocked (c : Checkpoint) : Prop where
  ran : Evaluate {} c.body (runBody {} c.body)
  phase : Boundary {} c.body (runBody {} c.body)
  typeError : ∃ f, gate c.body = .syncTypeError f ∧ (runBody {} c.body).error = some f
  unchanged : ¬ Ready (inputs c.body)
  actual : (runBody {} c.body).state.checkpoint = c.expected
  late : ∀ f, (runBody {} c.body).error = some f → f.during = false →
    c.expected = marks c.body ∧ (runBody {} c.body).state.cells.callable = false

theorem blocked {c : Checkpoint} (ok : c.check = true) : Blocked c := by
  rw [Checkpoint.check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨stop,visible⟩ := ok
  have ran := PromiseExecutor.runBody_evaluates {} c.body
  refine ⟨ran,ran.boundary,?_,?_,visible,?_⟩
  · unfold gate
    cases h : (runBody {} c.body).error with
    | some f => exact ⟨f,rfl,rfl⟩
    | none => rw [permitsLookup,gate,h] at stop; cases stop
  · intro enabled
    have lookup := (before_lookup _).mpr enabled
    rw [stop] at lookup
    cases lookup
  · intro f thrown late
    obtain ⟨full,post,_⟩ := PromiseExecutor.full_effect ran (by
      intro g h
      cases Option.some.inj (thrown.symm.trans h)
      exact late)
    refine ⟨visible.symm.trans full,?_⟩
    have fail := post.symm.trans thrown
    cases call : (runBody {} c.body).state.cells.callable with
    | false => rfl
    | true =>
      rw [(PromiseExecutor.Cells.well_formed _).mpr call] at fail
      cases fail

inductive Stops : List Checkpoint → Prop where
  | nil : Stops []
  | one : Blocked c → Stops cs → Stops (c::cs)

theorem stops {cs : List Checkpoint} (ok : cs.all Checkpoint.check = true) : Stops cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .one (blocked ok.1) (ih ok.2)

def target (custom : Bool) : PromiseTry.Attempt :=
  if custom then .throwing else .indirectEval

def Aborted (custom : Bool) (expected : PromiseTry.ExceptionKind) : Prop :=
  ∀ s, let a := target custom
    PromiseTry.Stopped s a (PromiseTry.abort s a) ∧
    (PromiseTry.abort s a).kind = expected ∧
    (PromiseTry.abort s a).state.world.tasks = s.world.tasks

theorem aborted {custom expected}
    (ok : decide ((target custom).kind = expected) = true) : Aborted custom expected := by
  intro s
  have h := PromiseTry.abort_stops s (target custom)
  exact ⟨h,h.kind.trans (of_decide_eq_true ok),h.tasks⟩
end JsProof.Test262.PromiseDictionaryGate
