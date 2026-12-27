import Test262ModuleOrderLink

/-!
Promise identities are allocated once per expression. The signaling
properties and the awaited promise are read through shared export cells.
The observer only sees the order of the finally bodies and the report.
Empty handlers and the value thunk preserve or absorb the actual outcome.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

open Async (Outcome)

inductive Side where
  | leaf | parent
  deriving Repr, DecidableEq

def Side.branch (p : Program) : Side → Branch
  | .leaf => p.leaf
  | .parent => p.parent

def Side.namespaceId : Side → Nat
  | .leaf => 1
  | .parent => 2

-- Distinct identities also for the Promise.all arrays. Their elements
-- are not projected by the program or by any thenable.
def startedArray : Async.Value := .object 3
def importsArray : Async.Value := .object 4
def unitResult : Outcome := .fulfilled (.scalar .undef)

inductive Cap where
  | cell (loc : Modules.Binding)
  | execution
  | top (s : Side)
  | dynamic (s : Side)
  | value (s : Side)
  | thunk (s : Side)
  | finalized (s : Side)
  | outer
  | caught (s : Side)
  | starts
  | release
  | imports
  | report
  deriving Repr, DecidableEq

inductive Reaction where
  | startParent
  | eachStart (i : Nat)
  | release
  | resume
  | propagate
  | publish (s : Side)
  | cleanup (s : Side)
  | restore (s : Side) (previous : Outcome)
  | adopt (fromCap toCap : Cap)
  | forward (toCap : Cap)
  | recover (s : Side)
  | eachImport (s : Side)
  | report
  deriving Repr, DecidableEq

abbrev Engine := Async.State Reaction
abbrev Job := Async.Job Reaction

structure World where
  engine : Engine := {}
  bindings : List (Cap × Nat) := []
  requests : List String := []
  starts : List Nat := []
  imports : List Side := []
  log : List Text := []
  reports : Nat := 0
  checks : List Bool := []
  trace : List Job := []
  deriving Repr

def lookup (k : Cap) : List (Cap × Nat) → Option Nat
  | [] => none
  | (key,id) :: rest => if key = k then some id else lookup k rest

def World.id (w : World) (k : Cap) := lookup k w.bindings

def alloc (w : World) (k : Cap) : Option World := do
  guard (w.id k).isNone
  return {w with engine := w.engine.alloc, bindings := (k,w.engine.fresh) :: w.bindings}

def listen (w : World) (k : Cap) (job : Reaction) : Option World := do
  let next ← w.engine.subscribe (← w.id k) job
  return {w with engine := next}

def settle (w : World) (k : Cap) (result : Outcome) : Option World := do
  let next ← w.engine.settle (← w.id k) result
  return {w with engine := next}

def thenDo (w : World) (parent child : Cap) (reaction : Reaction) : Option World := do
  listen (← alloc w child) parent reaction

-- A promise returned by a handler is adopted by a separate job. In
-- particular, a rejected intermediate can become handled after a turn.
def adopt (w : World) (src dest : Cap) : World :=
  {w with engine := {w.engine with queue := w.engine.queue ++ [(.adopt src dest,unitResult)]}}

def withResolvers (p : Setup) :=
  p.keys.foldlM (fun w x => alloc w (.cell ⟨p.provider,x⟩)) ({} : World)

def enter (p : Setup) (w : World) (s : Side) : Option World := do
  let u ← alloc w (.dynamic s)
  let v ← alloc u (.top s)
  let v := {v with requests := v.requests ++ [(s.branch p.code).request]}
  let t ← match s with
    | .leaf => do
      let t ← settle v (.cell p.leafReady) unitResult
      let t ← listen (← alloc t .execution) .execution .propagate
      listen t (.cell p.blocker) .resume
    | .parent => do
      let id ← v.id (.top .leaf)
      let some (.pending _) := v.engine.lookup id | none
      settle v (.cell p.parentReady) unitResult
  let t ← listen t (.top s) (.publish s)
  thenDo t (.dynamic s) (.finalized s) (.cleanup s)

def launch (p : Setup) : Option World := do
  let w ← withResolvers p
  let w ← thenDo w (.cell p.leafReady) .outer .startParent
  let w ← thenDo w .outer (.caught .parent) (.recover .parent)
  let w ← enter p w .leaf
  let w ← thenDo w (.finalized .leaf) (.caught .leaf) (.recover .leaf)
  let w ← alloc w .imports
  let w ← listen w (.caught .parent) (.eachImport .parent)
  let w ← listen w (.caught .leaf) (.eachImport .leaf)
  let w ← alloc w .starts
  let w ← listen w (.cell p.first) (.eachStart 0)
  let w ← listen w (.cell p.second) (.eachStart 1)
  let w ← thenDo w .starts .release .release
  thenDo w .imports .report .report

end JsProof.Test262.ModuleOrder
