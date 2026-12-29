import Test262IteratorProposalOrderEvents

/-! Fresh effect arrays are allocated only at the source reset sites.
The unbound state is distinct from an empty array. A null receiver
requires no effects binding and is checked before argument validation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalOrder
open Objects
open Values (Text)
open IteratorTrace (Memory data)
open IteratorProposalDirect (initial Arguments invoke accepts)
open IteratorProposalCall (bound)
open IteratorPlan (staticRead)
open Iteration.Proposal (Fault)
open GeneratorMeta (V)

structure Trial where
  args : Arguments
  effects : Effects
  err : Option Fault
  expected : List Text
  deriving Repr, Lean.ToExpr

inductive Command where
  | reset
  | primitive (args : Arguments) (error : Fault)
  | trial (q : Trial)
  deriving Repr, Lean.ToExpr

abbrev Program := List Command
abbrev State := Option ObjectId × Memory

def entries (h : Memory) (log k : Nat) : List Text → Bool
  | [] => true
  | x::xs =>
    decide (staticRead h log (Assign.indexKey k) = some (.primitive (.text x))) &&
      entries h log (k+1) xs

def agrees (h : Memory) (log : ObjectId) (xs : List Text) :=
  decide (staticRead h log Assign.lengthKey = some (IteratorProposalSequence.value xs.length)) &&
  entries h log 0 xs

def perform (h : Memory) (log : ObjectId) (q : Trial) : Option Memory := do
  guard (bound h q.args.method)
  let (a,t) := literal h log q.effects
  let (response,u) ← invoke (hooks a q.effects) t (.object a.iterator) true q.args
  guard (decide ((data u).invalid = false))
  guard (accepts q.err (response,u))
  guard (agrees u log q.expected)
  return u

def single (s : State) : Command → Option State
  | .reset => do
    let (log,t) ← IteratorMapped.literal s.2 []
    return (some log,t)
  | .primitive args err => do
    let (status,t) ← invoke IteratorInputs.context.hooks s.2 (.primitive .null) true args
    guard (accepts (some err) (status,t))
    return (s.1,t)
  | .trial q => do
    let log ← s.1
    let t ← perform s.2 log q
    return (some log,t)

def run (s : State) : Program → Option State
  | [] => some s
  | c::cs => (single s c).bind fun t => run t cs

def check (p : Program) := (run (none,initial) p).isSome

end JsProof.Test262.IteratorProposalOrder
