import Test262AsyncFromHelpersProgram

/-!
The pinned asyncHelpers.js harness distinguishes a zero-argument
success notification from a one-argument failure. Each async arrow returns
a native request promise. A resolving function adopts the returned promise
through an install job and a reaction. The handler's check also returns a
promise which the outer assertion capability adopts in the same way.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (Machine Message Payload Request Event Trace)

inductive Site where
  | subject
  | carrier
  | assertion
  deriving Repr, DecidableEq

/-- Install and transfer are distinct jobs. Carrier uses the explicitly
    called then method in asyncHelpers.js and needs no installation job. -/
inductive Kind where
  | install (site : Site)
  | transfer (site : Site) (target : Nat)
  | firstAwait
  | check
  | after
  | terminal
  | next
  | close
  | report
  deriving Repr, DecidableEq

def Kind.label : Kind → Kind
  | .transfer site _ => .transfer site 0
  | k => k

structure Log where
  caught : Bool := false
  iterations : Nat := 0
  probes : List Probe := []
  reactions : List Kind := []
  reports : List (Option Async.Value) := []
  deriving Repr

abbrev World := Machine Kind Log

def World.events (s : World) := s.log.filterMap Trace.event

def Program.measure (p : Program) (s : World) := p.watch.read s.events

def World.allocated (s : World) : Nat × World :=
  (s.tasks.fresh,{s with tasks := s.tasks.alloc})

def observe (s : World) (probe : Probe) : World :=
  {s with extra := {s.extra with probes := s.extra.probes ++ [probe]}}

def checkAll (s : World) : List Probe → Bool × World
  | [] => (true,s)
  | x :: xs =>
    let t := observe s x
    if x.ok then checkAll t xs else (false,t)

def succeed : Async.Outcome := .fulfilled (.scalar .undef)

def failure : Async.Outcome := .rejected (.testError 0)

def checks (p : Program) (s : World) : List Probe :=
  p.comparisons.map fun c =>
    let actual := match c.key with
      | .watch => p.measure s
      | .iterations => some s.extra.iterations
    .count c.key actual c.expected

def waiting (s : World) (src target : Nat) (kind : Kind) : Option World := do
  let tasks ← s.tasks.subscribe src (.client src target kind)
  pure {s with tasks}

def link (s : World) (src target : Nat) (site : Site) : Option World := do
  let (_,t) ← s.link src (.transfer site target)
  pure t

/-- A Promise Resolve Function applied to another native promise queues
    NewPromiseResolveThenableJob. The payload of this internal install job
    is a unit marker, not a user-visible promise settlement. -/
def adopt (s : World) (src target : Nat) (site : Site) : World :=
  let job : AsyncFromSync.Job Kind := (.client src target (.install site),succeed)
  {s with tasks := {s.tasks with queue := s.tasks.queue ++ [job]}}

/-- The installed resolving functions settle the target. The otherwise
    unobserved promise created by the then call fulfills with undefined. -/
def forward (s : World) (dst target : Nat) (out : Async.Outcome) : Option World := do
  let t ← s.settle target out
  t.settle dst succeed

def installed (s : World) (src dst : Nat) (site : Site) (out : Async.Outcome) :
    Option World := do
  guard (out = succeed)
  link s src dst site

def finish (s : World) (dst : Nat) (out : Async.Outcome) : Option World :=
  let report := match out with
    | .fulfilled _ => none
    | .rejected reason => some reason
  let extra := {s.extra with reports := s.extra.reports ++ [report]}
  Machine.settle {s with extra} dst succeed

def terminal (s : World) (src dst : Nat) (out : Async.Outcome) : Option World := do
  match ← s.answer src out with
  | .reject _ => s.settle dst out
  | .item v done =>
    let (ok,t) := checkAll s [.done done,.terminal v.value]
    t.settle dst (if ok then succeed else failure)

def expectedCtor : Scenario → Option Constructor
  | .loop _ => none
  | .direct c | .resumed c _ => some c

/-- The handler attached to resSettlementP sees the thrown object. It
    returns normally only after an exact constructor comparison. -/
def examine (p : Program) (s : World) (dst : Nat) (out : Async.Outcome) : Option World := do
  let expected ← expectedCtor p.scenario
  let actual := match out with
    | .fulfilled _ => none
    | .rejected e => p.constructor e
  let probe := Probe.constructor actual expected
  (observe s probe).settle dst (if probe.ok then succeed else failure)

def afterCheck (p : Program) (s : World) (dst : Nat) (out : Async.Outcome) : Option World := do
  match out with
  | .rejected _ => s.settle dst out
  | .fulfilled _ =>
    let (ok,t) := checkAll s (checks p s)
    if !ok then
      t.settle dst failure
    else
      match p.scenario with
      | .direct _ => t.settle dst succeed
      | .resumed _ _ =>
        let (req,u) ← t.request p.g first
        waiting u req dst .terminal
      | _ => none

def raise (p : Program) (s : World) (dst : Nat) (out : Async.Outcome) : Option World := do
  match out with
  | .rejected _ => s.settle dst out
  | .fulfilled _ =>
    let .resumed _ arg := p.scenario | none
    let (req,t) ← s.request p.g ⟨.raise,arg⟩
    pure (adopt t req dst .subject)

end JsProof.Test262.AsyncFromHelpers
