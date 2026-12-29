import Test262IteratorProposalCountsRealm

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalCounts
open Objects
open IteratorTrace (Memory Response data)
open IteratorPlan (staticRead)
open IteratorProposalValidation (Argument)
open IteratorProposalDirect (Arguments invoke)
open IteratorProposal (Method)
open GeneratorMeta (key)

inductive Expectation where
  | throws (error : IteratorProposalSteps.Error)
  | boolean (b : Bool)
  deriving Repr, Lean.ToExpr

structure Query where
  item : Argument
  skip : Option Argument
  expected : Expectation
  deriving Repr, Lean.ToExpr

def Query.args (q : Query) : Arguments := ⟨.includes,q.item,q.skip⟩

inductive Observation where
  | index (n : Nat)
  | returns (n : Nat)
  | closed (b : Bool)
  deriving Repr, Lean.ToExpr

inductive Command where
  | reset
  | query (q : Query)
  | inspect (obs : Observation)
  deriving Repr, Lean.ToExpr

structure Program where
  body : Body
  commands : List Command
  deriving Repr, Lean.ToExpr

def observes (c : Counts) : Observation → Bool
  | .index n => decide (c.index = .ofNat n)
  | .returns n => decide (c.returns = .ofNat n)
  | .closed b => decide (c.closed = b)

def accepts : Expectation → Response → Bool
  | .boolean b,(.normal (.primitive (.flag actual)),_) => decide (b = actual)
  | .throws .harness,(.throwValue (.object i),h) => decide ((h.node i).bind Object.prototype = some proto)
  | .throws .typeError,(.typeError,_) => true
  | _,_ => false

def single (b : Body) (h : Memory) : Command → Option Memory
  | .reset => do
    let c ← read h
    return write h {c with index := .ofNat 0}
  | .inspect obs => do
    let c ← read h
    guard (observes c obs)
    return h
  | .query q => do
    guard (decide (staticRead h receiver (key "includes") = some (.object Method.includes.id)))
    let (status,t) ← invoke (hooks b) h (.object receiver) false q.args
    guard (decide ((data t).invalid = false))
    guard (accepts q.expected (status,t))
    return t

def run (b : Body) (h : Memory) : List Command → Option Memory
  | [] => some h
  | c::cs => (single b h c).bind fun t => run b t cs

def check (p : Program) := (run p.body (home p.body) p.commands).isSome

end JsProof.Test262.IteratorProposalCounts
