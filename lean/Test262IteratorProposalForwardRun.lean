import Test262IteratorProposalForwardDrive

/-! Project numeric event counters only while each prefix length
is exactly representable. A poisonous return cannot produce this
observation, even when the script ignores the final result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalForward
open Objects
open IteratorTrace (Memory data)
open IteratorProposalSteps (history)
open IteratorProposalClosing (Frame Invocation)
open IteratorProposalStream (Hooks launch)
open Values (Datum)

structure Counts where
  gets : Nat
  calls : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Mode where
  | direct (n : Nat)
  | emptyLoop (before after : Counts)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Source
  invocation : Invocation
  mode : Mode
  deriving Repr, Lean.ToExpr

def poisoned : Mode → Bool
  | .direct _ => true
  | .emptyLoop .. => false

def measures (h : Memory) (c : Counts) :=
  decide ((history h).count "get" = c.gets ∧ (history h).count "call" = c.calls ∧
    c.gets ≤ ArraySearch.limit ∧ c.calls ≤ ArraySearch.limit)

def beforeOK (h : Memory) : Mode → Bool
  | .direct _ => true
  | .emptyLoop c _ => measures h c

def run (ops : Hooks) (f : Frame) (h : Memory) : Mode → Option Memory
  | .direct n => requests ops n f h
  | .emptyLoop _ after => do
    guard (acquire h f)
    let z ← exhaust ops 24 f h
    guard (measures z after)
    return z

def execute (p : Program) : Option Memory := do
  let xs ← p.source.values
  let (i,h) ← make (poisoned p.mode)
  guard (beforeOK h p.mode)
  let ops := hooks xs i
  let (f,t) ← launch ops h i p.invocation.method false p.invocation.width
  let z ← run ops f t p.mode
  guard (decide ((data z).invalid = false ∧ (history z).count "return" = 0))
  return z

def check (p : Program) := (execute p).isSome

end JsProof.Test262.IteratorProposalForward
