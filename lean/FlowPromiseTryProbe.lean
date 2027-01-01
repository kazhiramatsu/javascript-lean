import FlowLinearTrials
import FlowLinearStore
import Test262PromiseTryReport

/-!
Primitive receivers, non-constructible functions and user constructors
stop at distinct points. Symbols and custom receivers allocate before
the exception. A thrown value is caught by the assertion in this plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTryComposition
open PromiseTry
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

abbrev Code := Flow.Linear.Code State

def reserve : Code Unit := .read fun s => .write s.reserve (.done ())

def log (e : Event) : Code Unit := .read fun s => .write (s.log e) (.done ())

def caught (kind : ExceptionKind) : Code Thrown :=
  .read fun s =>
    let reason := match kind with
      | .typeError => Async.Value.object s.world.nextObject
      | .testError => Async.Value.testError s.world.nextObject
    reserve.bind fun _ =>
      (log (.raised reason)).bind fun _ => .read fun t => .done ⟨kind,reason,t⟩

def stop : Attempt → Code Thrown
  | .primitive v =>
    let initial : Code Unit := match v with
      | .symbol => .read fun s =>
        .write {s.log (.symbol s.symbols) with symbols := s.symbols+1} (.done ())
      | .scalar _ => .done ()
    initial.bind fun _ => (log .nonObject).bind fun _ => caught .typeError
  | .indirectEval => (log .nonConstructor).bind fun _ => caught .typeError
  | .throwing =>
    .read fun s => reserve.bind fun _ =>
      (log (.custom s.world.nextObject)).bind fun _ => caught .testError

theorem stop_eq (p : Attempt) (s : State) :
    effect (stop p) s = some (abort s p,(abort s p).state) := by
  cases p with
  | primitive v => cases v <;> rfl
  | _ => rfl

theorem stopped {p : Attempt} {s t : State} {x : Thrown} :
    Flow.VM.Trace expansion (Flow.VM.start (stop p) s) (Flow.VM.start (.done x) t) ↔
      x = abort s p ∧ t = x.state ∧ Stopped s p x := by
  rw [Flow.Linear.trace_iff,stop_eq]
  constructor
  · intro h; cases h; exact ⟨rfl,rfl,abort_stops ..⟩
  · rintro ⟨rfl,rfl,_⟩; rfl

def record (ok : Bool) : Code Bool :=
  .read fun s => .write {s with world := s.world.check ok} (.done ok)

def probe (p : Probe) : Code Bool :=
  (stop p.receiver).bind fun x => record (decide (x.kind = p.expected))

theorem probe_eq (p : Probe) (s : State) :
    effect (probe p) s = some (PromiseTry.probe s p) := by
  rw [probe,Flow.Linear.sequence,stop_eq]
  rfl

theorem probes_eq (ps : List Probe) (s : State) :
    effect (run probe ps) s = some (probes s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [run,Flow.Linear.sequence,probe_eq,probes]
    cases PromiseTry.probe s p with
    | mk b t =>
      cases b with
      | false => rfl
      | true => exact ih t

def checks := run record

theorem checks_eq (bs : List Bool) (s : State) :
    effect (checks bs) s = some (verify s bs) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true => exact ih {s with world := s.world.check true}

theorem checks_iff {bs : List Bool} {s t : State} :
    Flow.VM.Trace expansion (Flow.VM.start (checks bs) s) (Flow.VM.start (.done true) t) ↔
      Recorded s bs t := by
  rw [Flow.Linear.trace_iff,checks_eq,Option.some.injEq,verify_iff]

end JsProof.Test262.PromiseTryComposition
