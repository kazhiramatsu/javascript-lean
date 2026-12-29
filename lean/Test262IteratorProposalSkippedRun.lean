import Test262IteratorProposalSkippedRealm

/-! The wrapper evaluates its argument before allocating a receiver.
An inline hook instead evaluates after method lookup on the shared
receiver. Both reject the original, unconverted value. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalSkipped
open Objects
open Values (Text)
open IteratorProposalGenerator (Expression Memory Cell rangeId)
open IteratorProposalValidation (Argument)
open IteratorProposal (Method)
open IteratorPlan (staticRead)
open Iteration.Proposal (Fault validate start)
open GeneratorMeta (key V)

inductive InputValue where
  | literal (e : Expression)
  | big (n : Nat)
  deriving Repr, Lean.ToExpr

def eval (h : Memory) : InputValue → Option (V × Memory)
  | .literal e => IteratorProposalGenerator.eval h e
  | .big n => some (.primitive (.big (.ofNat n)),h)

structure Claim where
  item : Argument
  fault : Fault
  closed : Bool
  deriving Repr, Lean.ToExpr

structure Call where
  argument : InputValue
  label : Text
  deriving Repr, Lean.ToExpr

structure Hook where
  argument : Expression
  expected : Claim
  converted : Bool
  deriving Repr, Lean.ToExpr

inductive Program where
  | wrapper (claim : Claim) (calls : List Call)
  | shared (checks : List Hook)
  deriving Repr, Lean.ToExpr

def lookup (r : Receiver) (h : Memory) :=
  decide (staticRead h r.self (key "includes") = some (.object Method.includes.id))

def recognizes : Fault → Iteration.Guard.Prepared Cell → Bool
  | .typeError,(.typeError,_) => true
  | .rangeError,(.throwValue (.object i),h) =>
    decide (staticRead h i (key "constructor") = some (.object rangeId))
  | _,_ => false

def invoke (r : Receiver) (h : Memory) (x arg : V) (claim : Claim) : Option Memory := do
  let req := Iteration.Proposal.Request.includes x arg
  guard (decide (validate req = .reject claim.fault))
  let out ← start (context r) h req (.object r.self)
  guard (recognizes claim.fault out)
  let t := out.2
  guard (decide (t.extra.invalid = false ∧ t.extra.converted = false ∧
    t.extra.closed = 1 ∧ claim.closed = true))
  return t

def wrapped (claim : Claim) (h : Memory) (q : Call) : Option Memory := do
  let (v,t) ← eval h q.argument
  let (r,u) := fresh t
  guard (lookup r u)
  let x ← claim.item.eval
  invoke r u x v claim

def inlineHook (r : Receiver) (h : Memory) (q : Hook) : Option Memory := do
  let t := reset h
  guard (lookup r t)
  let x ← q.expected.item.eval
  let (v,u) ← IteratorProposalGenerator.eval t q.argument
  guard (decide (q.converted = false))
  invoke r u x v q.expected

def run {α : Type} (f : Memory → α → Option Memory) (h : Memory) : List α → Option Memory
  | [] => some h
  | x::xs => (f h x).bind fun t => run f t xs

def execute : Program → Option Memory
  | .wrapper claim qs => run (wrapped claim) initial qs
  | .shared qs =>
    let (r,t) := fresh initial
    run (inlineHook r) t qs

def check (p : Program) := (execute p).isSome

end JsProof.Test262.IteratorProposalSkipped
