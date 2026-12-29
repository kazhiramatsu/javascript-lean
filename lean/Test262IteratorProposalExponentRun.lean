import Test262IteratorProposalExponentNumbers

/-! Each expression uses the same empty generator. Rejections close
it even when it is already completed. Valid sizes capture a record
and allocate a helper without constructing a buffer of that size. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalExponent
open Objects
open IteratorTrace (helperProto)
open IteratorProposalGenerator (Memory Cell context rangeId prepare)
open IteratorPlan (staticRead)
open Iteration.Proposal (Request Fault validate start)
open Iteration.Guard (Prepared)
open GeneratorMeta (key)

inductive Mode where
  | chunks | windows
  deriving Repr, Lean.ToExpr

def Mode.method : Mode → IteratorProposal.Method
  | .chunks => .chunks
  | .windows => .windows

def Mode.request (m : Mode) (n : Values.Number) : Request :=
  IteratorProposalValidation.request m.method (.primitive (.number n)) .undef

structure Trial where
  size : Size
  expected : Option Fault
  deriving Repr, Lean.ToExpr

structure Program where
  method : Mode
  trials : List Trial
  deriving Repr, Lean.ToExpr

def finish (h : Memory) : Option Fault → Prepared Cell → Option Memory
  | some .rangeError,(.throwValue (.object e),t) => do
    guard (decide (staticRead t e (key "constructor") = some (.object rangeId)))
    guard (decide (t.extra.invalid = false ∧ t.extra.closed = h.extra.closed+1))
    return t
  | none,(.normal _,t) => do
    guard (decide (t.extra.invalid = false ∧ t.extra.closed = h.extra.closed))
    return (t.allocate {prototype := some helperProto}).2
  | _,_ => none

def trial (p : Powers) (m : Mode) (i : ObjectId) (h : Memory) (q : Trial) : Option Memory := do
  guard (decide (staticRead h i (key m.method.name) = some (.object m.method.id)))
  let n ← q.size.eval p
  let out ← start (context i) h (m.request n) (.object i)
  finish h q.expected out

def run (p : Powers) (m : Mode) (i : ObjectId) : Memory → List Trial → Option Memory
  | h,[] => some h
  | h,q::qs => (trial p m i h q).bind (fun t => run p m i t qs)

def execute (p : Powers) (s : Program) : Option Memory := do
  let (i,h) ← prepare
  run p s.method i h s.trials

def check (s : Program) := (execute target s).isSome

end JsProof.Test262.IteratorProposalExponent
