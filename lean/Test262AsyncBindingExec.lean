import Test262AsyncBindingRead
import Test262Async
import Test262Reaction

/-!
ECMA-262 (2025) §§15.6.2, 27.6.3, 27.2.2.
Parameter initialization precedes suspension. The first next request
runs the body, which cannot yield in this fragment. The next promise
and both reactions are distinct capabilities. A synchronous binding
error reaches the caller without any request. A body throw rejects the
next promise and bypasses the fulfillment-only comparison.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncBinding
open Destructuring (Action State)
open Async (Outcome)

def params (p : Program) : Action Unit := do
  Destructuring.enter p.call.site
  let value ← Destructuring.expression "" p.call.argument
  Destructuring.invokeSite p.call.site
  Destructuring.scope p.call
  Destructuring.bindValue p.call.pattern value
  Destructuring.log .suspended

def create (p : Program) : Action Unit := do
  Destructuring.require p.call.site.generator
  Destructuring.commands Destructuring.initial p.call.setup
  Destructuring.publishHolder p.call.site
  params p

def Program.start (p : Program) := (create p).run (Destructuring.entryState p.call)

-- The job domain is separate from the binding heap. The first result
-- object has value undefined and done=true. The argument of the first
-- callback is unused. Its only reachable observation is the global
-- counter. The profile has no way to install a then getter on a result.
inductive Tag where
  | compare | notify
  deriving Repr, DecidableEq

inductive Main where
  | normal
  | abrupt (e : Destructuring.Error)
  deriving Repr, DecidableEq

structure World where
  data : State
  tasks : Async.State Tag := {}
  host : Async.Runtime := {}
  deriving Repr

def response : Except Destructuring.Error Unit → Outcome
  | .ok () => .fulfilled (.object 0)
  | .error .test => .rejected (.testError 0)
  | .error _ => .rejected (.object 0)

def scheduled (r : Outcome) : Option (Async.State Tag) := do
  let result ← ({} : Async.State Tag).alloc.settle 0 r
  let then1 ← result.alloc.subscribe 0 .compare
  then1.alloc.subscribe 1 .notify

def afterBody (s : State) (tasks : Async.State Tag) : World :=
  { data := { s with locals := [] }, tasks }

def first (helpers : Bool) (p : Program) (ready : State) : Option World := do
  let (out,t) ← (Destructuring.runBody helpers p.call).run ready
  return afterBody t (← scheduled (response out))

def World.settle (s : World) (id : Nat) (r : Outcome) : Option World := do
  let tasks ← s.tasks.settle id r
  return { s with tasks }

def success (s : World) : World :=
  { s with data := { s.data.push .asserted with checks := s.data.checks+1 },
           host := s.host.push (.check true) }

def failure (s : World) : World :=
  { s with host := { s.host.push (.check false) with checks := false } }

def observe (p : Program) (s : World) : Option World := do
  let v ← Destructuring.global s.data p.counter
  if v = .num p.expected then (success s).settle 1 Async.unitResult
  else (failure s).settle 1 (.rejected (.testError 1))

def handle (p : Program) (s : World) : Async.Job Tag → Option World
  | (.compare,.fulfilled _) => observe p s
  | (.compare,.rejected reason) => s.settle 1 (.rejected reason)
  | (.notify,.fulfilled v) | (.notify,.rejected v) =>
    { s with host := s.host.report v }.settle 2 Async.unitResult

def pop (s : World) : World :=
  { s with tasks := { s.tasks with queue := s.tasks.queue.tail } }

def engine (p : Program) : Reactions.Engine World (Async.Job Tag) :=
  ⟨fun s => s.tasks.queue,pop,handle p⟩

def Program.run (p : Program) (helpers : Bool) (fuel : Nat) : Option (Main × World) := do
  let (r,s) ← p.start
  match r with
  | .error e => return (.abrupt e,{ data := s })
  | .ok () =>
    let w ← first helpers p s
    return (.normal,← (engine p).run w fuel)

def World.observed (s : World) : Async.Runtime :=
  { s.host with promises := { unhandled := s.tasks.unhandled } }

def verdict (m : Main) (s : World) : Async.Verdict :=
  match m with
  | .abrupt _ => .abrupt
  | .normal =>
    if s.tasks.queue.isEmpty then Async.verdict .normal s.observed else .active

def approved : Option (Main × World) → Bool
  | some (m,s) => decide (verdict m s = .complete)
  | none => false

def Program.check (p : Program) (helpers : Bool) : Bool := approved (p.run helpers 2)

end JsProof.Test262.AsyncBinding
