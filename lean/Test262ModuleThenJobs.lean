import Test262ModuleThenObserve

/-!
Promise jobs from completion of the target module to the observer.
Every continuation subscribes to the preceding capability. Return in an
async generator has a second await, then the request is fulfilled with an
iterator result. The only reachable objects across jobs are the namespace,
the two distinct shapes of iterator result and the harness exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

open Async (Outcome)
open ModuleDynamic (returned assertionFailed)

def namespaceValue : Outcome := .fulfilled (.object 0)
def namespaceResult : Outcome := .fulfilled (.object 1)
def completionResult : Outcome := .fulfilled (.object 2)

inductive Op where
  | publish
  | identity
  | returnNamespace
  | awaitReturn
  | wrap
  | consume
  | resume
  | complete
  | checkCount (expected : Datum)
  | notify
  | pass
  deriving Repr, DecidableEq

def Frame.plan : Frame → List Op
  | .direct _ | .asyncSide => [.consume,.notify,.pass]
  | .awaitNamespace => [.returnNamespace,.consume,.notify,.pass]
  | .awaitHandler => [.consume,.resume,.notify,.pass]
  | .generatorValue => [.awaitReturn,.wrap,.consume,.notify,.pass]
  | .generatorCount d => [.consume,.complete,.checkCount d,.notify,.pass]
  | .asyncBody => [.consume,.notify]

def Request.operations (r : Request) : List Op :=
  .publish :: (if r.program.chain.identity then [.identity] else []) ++ r.program.frame.plan

structure Reaction where
  op : Op
  target : Nat
  deriving Repr, DecidableEq

abbrev Engine := Async.State Reaction

structure State where
  view : View
  engine : Engine
  comparisons : List Bool := []
  reports : List Outcome := []
  events : List Op := []
  deriving Repr

def bind (s : Engine) (id : Nat) : List Op → Option Engine
  | [] => some s
  | op :: rest => do
    let next ← s.alloc.subscribe id ⟨op,s.fresh⟩
    bind next s.fresh rest

-- The asynchronous function whose caller ignores its result settles
-- immediately. Its import and subsequent reactions remain observable.
def initial (r : Request) (w : World) : Option State := do
  let base : Engine := {}
  let pending ← bind base.alloc 0 r.operations
  let pending ← if r.program.frame == .asyncSide then pending.alloc.settle pending.fresh returned
    else pure pending
  let engine ← pending.settle 0 returned
  return ⟨⟨w,0,0⟩,engine,[],[],[]⟩

def compared (s : State) (v : View) (ok : Bool) : Outcome × State :=
  (if ok then returned else assertionFailed,{s with view := v, comparisons := ok :: s.comparisons})

def deliver (r : Request) (s : State) (v : Outcome) : Op → Option (Outcome × State)
  | .publish => do
    guard (v == returned && r.noThen s.view.world)
    return (namespaceValue,s)
  | .identity | .returnNamespace | .awaitReturn => do
    guard (v == namespaceValue && r.noThen s.view.world)
    return (namespaceValue,s)
  | .wrap => do
    guard (v == namespaceValue)
    return (namespaceResult,s)
  | .consume => do
    guard (v == if r.program.frame.iterator then namespaceResult else namespaceValue)
    let (after,ok) ← process r r.program.body s.view
    return compared s after ok
  | .resume => do
    guard (v == returned || v == assertionFailed)
    return (v,s)
  | .complete => do
    guard (v == returned || v == assertionFailed)
    return (if v == returned then completionResult else v,s)
  | .checkCount expected => do
    if v == assertionFailed then return (v,s)
    guard (v == completionResult)
    let ok := Harness.same (.number (.ofNat s.view.count)) expected
    return compared s {s.view with comparisons := s.view.comparisons+1} ok
  | .notify => do
    guard (v == returned || v == assertionFailed)
    return (returned,{s with reports := v :: s.reports})
  | .pass => do
    guard (v == returned)
    return (v,s)

def react (r : Request) (s : State) (job : Async.Job Reaction)
    (remaining : List (Async.Job Reaction)) : Option State := do
  let (result,t) ← deliver r s job.2 job.1.op
  let engine ← {t.engine with queue := remaining}.settle job.1.target result
  return {t with engine, events := t.events ++ [job.1.op]}

def run (r : Request) : Nat → State → Option State
  | 0,_ => none
  | fuel+1,s =>
    match s.engine.queue with
    | [] => some s
    | job :: rest => react r s job rest >>= run r fuel

end JsProof.Test262.ModuleThen
