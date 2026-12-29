import Test262IteratorProposalFinite

/-! Each statement starts a new generator. The optional first request
consumes the existing cursor before the proposal method runs.
The two forms of invocation check their method lookup on the proper
side of evaluation of the generator expression. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalResult
open Objects
open GeneratorMeta (V key)
open IteratorProposal (Method)
open IteratorProposalSequence (Memory data home generate value hooks)
open IteratorProposalFinite (Expectation deliver accepts openMethod)
open IteratorProposalValidation (request)
open IteratorProposalCall (bound)
open IteratorCrossBrand (nextFn)
open IteratorPlan (staticRead)
open Iteration.Proposal (validate)

structure Statement where
  method : Method
  size : Nat
  borrow : Bool
  afterStep : Option Bool
  expect : Expectation
  deriving Repr, Lean.ToExpr

structure Program where
  yields : List Nat
  statements : List Statement
  deriving Repr, Lean.ToExpr

def prior (h : Memory) (i : ObjectId) : Option Bool → Option Memory
  | none => some h
  | some done => do
    guard (decide (staticRead h i Keyed.Constructor.nextKey = some (.object nextFn)))
    let (.normal (.object j),t) := (hooks i).call nextFn (.object i) [] h | none
    guard (decide (staticRead t j IteratorResult.valueKey = some .undef))
    guard (decide (staticRead t j IteratorResult.doneKey = some (.primitive (.flag done))))
    return t

def execute (h : Memory) (ns : List Nat) (q : Statement) : Option Memory := do
  guard (!q.borrow || bound h q.method)
  let (i,t) ← generate h ns
  let u ← prior t i q.afterStep
  guard (q.borrow || decide (staticRead u i (key q.method.name) = some (.object q.method.id)))
  let size := value q.size
  let .accept plan := validate (request q.method size .undef) | none
  let (.normal (_,r),v) ← openMethod u i q.method size q.borrow | none
  let (answer,z) ← deliver v i r plan
  guard (decide ((data z).invalid = false))
  guard (accepts z answer q.expect)
  return z

def run (ns : List Nat) (h : Memory) : List Statement → Option Memory
  | [] => some h
  | q::qs => (execute h ns q).bind fun t => run ns t qs

def check (p : Program) := (run p.yields home p.statements).isSome

end JsProof.Test262.IteratorProposalResult
