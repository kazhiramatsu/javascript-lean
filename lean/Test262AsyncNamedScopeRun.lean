import Test262AsyncNamedScopeCell

/-!
Both ordinary and asynchronous clients of a single invocation. Explicit Promise allocation and subscriptions model the additional generator Await on return, and the separate Test262 asyncTest reaction. The pure invocation report is consumed at entry, which is delayed for generator calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNamedScope
open Async (Outcome)

inductive Tag where
  | start | returnValue | resume | done
  deriving DecidableEq, Lean.ToExpr

abbrev World := Async.State Tag

inductive Event where
  | enter | suspendedStart | advance | awaitReturn | caught | returned
  | checkCount | done
  deriving DecidableEq, Lean.ToExpr

structure Machine where
  world : World
  events : List Event

def self : Async.Value := .object 0
def error : Async.Value := .object 1
def generatorObject : Async.Value := .object 2
def resultObject : Async.Value := .object 3
def undef : Async.Value := .scalar .undef

/-- With pristine prototypes, neither the returned function, the
generator nor the iterator result is thenable. resultObject is the
iterator result with value self and done true. The only possible reason
is a fresh intrinsic TypeError. -/
def outcome : Exit Data → Option Outcome
  | .returned .self => some (.fulfilled self)
  | .returned .one => none
  | .threwTypeError => some (.rejected error)

def compare (catchError : Bool) (report : Report) : Option (List Event) := do
  guard (report.1 == 1)
  match catchError, report.2 with
  | true,.threwTypeError => pure [.caught,.checkCount]
  | false,.returned .self => pure [.returned,.checkCount]
  | _,_ => none

/-- The outer helper Promise is 0. Await subscribes to the result of
ref(), or to the immediate resolution of a generator object, on 1.
asyncTest subscribes to 0 after the synchronous prefix and reserves
2 for the Promise returned by its final then. -/
def prepare (generator : Bool) (report : Report) : Option Machine := do
  let w : World := ({} : World).alloc.alloc
  let first ← if generator then some (Outcome.fulfilled generatorObject) else outcome report.2
  let w ← w.settle 1 first
  let w ← w.subscribe 1 (if generator then .start else .resume)
  let w ← w.alloc.subscribe 0 .done
  let event := if generator then Event.suspendedStart else .enter
  return ⟨w,[event]⟩

/-- The first awaited continuation calls next(). Promise 3 receives
the iterator result. On normal return the generator itself awaits its
return operand via 4 before resolving 3. A throw skips this Await. -/
def advance (report : Report) (arg : Outcome) (w : World) : Option World := do
  guard (decide (arg = .fulfilled generatorObject))
  let w := w.alloc
  let w ← match ← outcome report.2 with
    | .fulfilled v => do
      let w ← w.alloc.settle 4 (.fulfilled v)
      w.subscribe 4 .returnValue
    | .rejected e => w.settle 3 (.rejected e)
  w.subscribe 3 .resume

def reply (generator : Bool) : Exit Data → Option Outcome
  | .threwTypeError => some (.rejected error)
  | .returned .self => some (.fulfilled (if generator then resultObject else self))
  | .returned .one => none

/-- Queue entries always cross a job boundary. A temporarily unhandled
rejection from a synchronous throw must already have a subscriber by
then. The same invariant is checked at quiescence. -/
def step (generator catchError : Bool) (report : Report) (m : Machine) :
    Option Machine := do
  guard m.world.unhandled.isEmpty
  let (tag,arg) :: queue := m.world.queue | none
  let w := { m.world with queue }
  match tag with
  | .start =>
    let w ← advance report arg w
    pure ⟨w,m.events ++ [.advance,.enter]⟩
  | .returnValue =>
    guard (decide (arg = .fulfilled self))
    let w ← w.settle 3 (.fulfilled resultObject)
    pure ⟨w,m.events ++ [.awaitReturn]⟩
  | .resume =>
    let wanted ← reply generator report.2
    guard (decide (arg = wanted))
    let suffix ← compare catchError report
    let w ← w.settle 0 (.fulfilled undef)
    pure ⟨w,m.events ++ suffix⟩
  | .done =>
    guard (decide (arg = .fulfilled undef))
    let w ← w.settle 2 (.fulfilled undef)
    pure ⟨w,m.events ++ [.done]⟩

def trace (generator catchError : Bool) (report : Report) :
    Nat → Machine → Option (List Event)
  | 0, m => do
    guard m.world.queue.isEmpty
    guard m.world.unhandled.isEmpty
    let some (.settled (.fulfilled v)) := m.world.lookup 2 | none
    guard (decide (v = undef))
    return m.events
  | n+1, m => do
    let next ← step generator catchError report m
    trace generator catchError report n next

def jobs (generator catchError : Bool) : Nat :=
  if generator then if catchError then 3 else 4 else 2

def execute (p : Program) (report : Report) : Option (List Event) := do
  if p.asynchronous then
    let m ← prepare p.generator report
    trace p.generator p.catchError report (jobs p.generator p.catchError) m
  else
    let seen ← compare p.catchError report
    let entered := if p.generator then [Event.suspendedStart,.advance,.enter] else [.enter]
    pure (entered ++ seen)

def run (strict : Bool) (p : Program) : Option (List Event) := do
  let report ← perform strict p.site
  execute p report

end JsProof.Test262.AsyncNamedScope
