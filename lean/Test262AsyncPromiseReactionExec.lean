import Test262AsyncPromiseReactionFrame

/-!
Only inert primitive values and distinct empty objects can be resolved. Error identifiers are indexed by the current event count. Every throw adds an event before control leaves the current callback. All writes are bounded by the closed grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Async (Outcome)

-- Each action has an explicit normal fall-through, early return or throw.
-- The first throw terminates this callback and keeps previous writes.
abbrev Progress := Option Outcome × Core

def scriptFrame : Frame := ⟨globalValue,[]⟩

def raise (s : Core) (testError : Bool) : Progress :=
  let id := s.trace.length + 2
  let e := if testError then Async.Value.testError id else .object id
  (some (.rejected e),s.note (.raise e))

def effect (cfg : Config) (frame : Frame) (s : Core) : Effect → Progress
  | .push x => (none,s.note (.push (evaluate cfg (view s.trace) frame x)))
  | .inc cell => (none,s.note (.increment cell))
  | .append text => (none,s.note (.append text))
  | .report x => (none,s.note (.report (evaluate cfg (view s.trace) frame x)))
  | .guardTest check failure =>
    if test cfg (view s.trace) frame check then (none,s.note (.check true))
    else (some Async.unitResult,s.note (.diagnostic failure.message
      (failure.detail.map (evaluate cfg (view s.trace) frame))))
  | .assertion check =>
    if test cfg (view s.trace) frame check then (none,s.note (.check true))
    else raise (s.note (.check false)) true
  | .raise isTest => raise s isTest

def body (cfg : Config) (frame : Frame) (s : Core) : List Effect → Outcome × Core
  | [] => (Async.unitResult,s)
  | op :: rest =>
    match effect cfg frame s op with
    | (none,t) => body cfg frame t rest
    | (some out,t) => (out,t)

def Core.alloc (s : Core) : Core := {s with tasks := s.tasks.alloc}

def Core.settle (s : Core) (id : Nat) (r : Outcome) : Option Core := do
  let tasks ← s.tasks.settle id r
  return {s.note (.settle id r) with tasks}

def Core.source (s : Core) : Option Outcome → Option Core
  | none => some s.alloc
  | some r => s.alloc.settle s.tasks.fresh r

def Core.sources (s : Core) : List (Option Outcome) → Option Core
  | [] => some s
  | r :: rest => do (← s.source r).sources rest

-- The only supported observable constructor lookup is the own getter
-- on source zero. It increments a cell and returns the pristine Promise.
def inspect (cfg : Config) (id : Nat) (s : Core) : Core :=
  if cfg.getter && id == 0 then s.note (.increment .constructorReads) else s

def register (cfg : Config) (id : Nat) (target : Target) (s : Core) : Option Core := do
  let u := (inspect cfg id s).alloc
  let dest := s.tasks.fresh
  let tasks ← u.tasks.subscribe id ⟨id,dest,target⟩
  return {u.note (.registered id dest) with tasks}

def chain (cfg : Config) (s : Core) (id : Nat) : List Link → Option Core
  | [] => some s
  | link :: rest => do chain cfg (← register cfg id (.ordinary link) s) s.tasks.fresh rest

def advance (t : Option Core) : Option Progress := do return (none,← t)

def act (cfg : Config) (f : Frame) (s : Core) : Action → Option Progress
  | .effect op => some (effect cfg f s op)
  | .resolve id r => advance (s.settle id r)
  | .chain id links => advance (chain cfg s id links)

def proceed {α : Type} (run : Core → α → Option Progress) (s : Core) :
    List α → Option (Outcome × Core)
  | [] => some (Async.unitResult,s)
  | op :: rest => do
    let (stop,t) ← run s op
    match stop with
    | none => proceed run t rest
    | some r => return (r,t)

def tick (cfg : Config) (s : Core) (code : List Action) (links : List Link) : Option Core := do
  let t ← s.source (some Async.unitResult)
  let u ← register cfg s.tasks.fresh (.deferred code) t
  chain cfg u t.tasks.fresh links

def top (cfg : Config) (s : Core) : Top → Option Progress
  | .action op => act cfg scriptFrame s op
  | .later code links => advance (tick cfg s code links)

def Program.launch (p : Program) (strict : Bool) : Option (Outcome × Core) := do
  let s ← Core.sources {} p.sources
  proceed (top (p.config strict)) s p.code

end JsProof.Test262.AsyncPromiseReaction
