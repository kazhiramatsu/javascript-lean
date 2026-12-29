import Test262IteratorProposalClosingOpen

/-! Explicit next/return requests, caught exceptions, readback and
counter checks. A raw throw can never satisfy an ignored request. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalClosing
open Objects
open IteratorTrace (Memory Response data)
open IteratorProposalSteps (Error history accepts)
open IteratorPlan (staticRead)
open Iteration.Helper (Request)

inductive Counter where
  | advance
  | close
  deriving Repr, Lean.ToExpr

def Counter.label : Counter → String
  | .advance => "nextCount"
  | .close => "returnCount"

inductive Expected where
  | ignored
  | throws (e : Error)
  | result (done : Bool)
  deriving Repr, Lean.ToExpr

inductive Command where
  | call (op : Request) (want : Expected)
  | count (counter : Counter) (want : Nat)
  | assign (invocation : Invocation)
  deriving Repr, Lean.ToExpr

structure Program where
  body : Body
  start : Invocation
  commands : List Command
  deriving Repr, Lean.ToExpr

def observe : Expected → Response → Bool
  | .ignored,r => accepts .ignored r
  | .throws e,r => accepts (.throws e) r
  | .result done,(.normal (.object i),h) =>
    decide (staticRead h i IteratorResult.doneKey = some (.primitive (.flag done)) ∧
      staticRead h i IteratorResult.valueKey = some .undef)
  | .result _,_ => false

def property : Request → Key
  | .next => Keyed.Constructor.nextKey
  | .leave => Assignment.Closing.returnKey

def fn : Request → ObjectId
  | .next => IteratorTrace.nextFn
  | .leave => IteratorTrace.returnFn

def call (b : Body) (f : Frame) (h : Memory) (op : Request) (want : Expected) :
    Option (Frame × Memory) := do
  guard (decide (staticRead h f.helper (property op) = some (.object (fn op))))
  let (cursor,status,t) ← Iteration.Proposal.Group.resume
    (machine b f.source f.record) 24 h f.saved op
  guard (decide ((data t).invalid = false))
  guard (observe want (status,t))
  return ({f with saved := cursor},t)

def counter (h : Memory) (c : Counter) := (history h).count c.label

def single (b : Body) (cls : ObjectId) (f : Frame) (h : Memory) :
    Command → Option (Frame × Memory)
  | .call op result => call b f h op result
  | .count c n => do
    guard (decide (counter h c = n))
    return (f,h)
  | .assign a => begin b cls h a

def run (b : Body) (cls : ObjectId) (f : Frame) (h : Memory) :
    List Command → Option Memory
  | [] => some h
  | c::cs => do
    let (g,t) ← single b cls f h c
    run b cls g t cs

def execute (p : Program) : Option Memory := do
  let (cls,h) ← define p.body
  let (f,t) ← begin p.body cls h p.start
  run p.body cls f t p.commands

def check (p : Program) := (execute p).isSome

end JsProof.Test262.IteratorProposalClosing
