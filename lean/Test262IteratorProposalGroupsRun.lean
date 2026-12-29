import Test262IteratorProposalCollect

/-! Group a finite, side-effect-free sequence. For the generator loop,
check each JS numeric comparison and prefix increment. We can collect
its yields before demand because the only loop binding is local and
immutable from the outside. The last internal increment is used
only when the helper requests the completion step. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProposalGroups
open Objects
open GeneratorMeta (key V)
open IteratorProposalSequence (Memory data value collect home arrayCtor testFn)
open IteratorPlan (staticRead)
open IteratorSurface (globalId)
open Values (Number)

inductive InputSequence where
  | explicit (ns : List Nat)
  | count (n : Nat)
  deriving Repr, Lean.ToExpr

inductive Assertion where
  | length (n : Nat)
  | items (index : Nat) (contents : List Nat)
  | array (index : Nat)
  | distinct (first second : Nat)
  deriving Repr, Lean.ToExpr

structure Query where
  input : InputSequence
  method : IteratorProposal.Method
  size : Nat
  option : ArrayScripts.Constant
  assertions : List Assertion
  deriving Repr, Lean.ToExpr

abbrev Program := List Query

def loop (bound : Number) (i : Nat) : Nat → Option (List Nat)
  | 0 => do
    guard (!Number.lt (.ofNat i) bound)
    return []
  | n+1 => do
    guard (Number.lt (.ofNat i) bound)
    let next ← Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1)
    guard (decide (next = .ofNat (i+1)))
    return i :: (← loop bound (i+1) n)

def values : InputSequence → Option (List Nat)
  | .explicit ns => some ns
  | .count n => do
    guard (decide (n ≤ 16))
    loop (.ofNat n) 0 n

def reads (h : Memory) (owner : ObjectId) (k : Key) (n : Nat) : Bool :=
  decide (staticRead h owner k = some (value n))

def dense (h : Memory) (owner : ObjectId) (i : Nat) : List Nat → Bool
  | [] => true
  | n::ns => reads h owner (Assign.indexKey i) n && dense h owner (i+1) ns

def element (h : Memory) (id i : Nat) : Option ObjectId := do
  let .object j ← staticRead h id (Assign.indexKey i) | none
  guard ((data h).arrays.any (fun k => decide (j = k)))
  return j

def observe (h : Memory) (id : ObjectId) : Assertion → Bool
  | .length n => reads h id Assign.lengthKey n
  | .array i =>
    decide (staticRead h globalId (key "Array") = some (.object arrayCtor)) &&
    decide (staticRead h arrayCtor (key "isArray") = some (.object testFn)) &&
    (element h id i).isSome
  | .items i ns =>
    match element h id i with
    | none => false
    | some j => reads h j Assign.lengthKey ns.length && dense h j 0 ns
  | .distinct i j =>
    match element h id i, element h id j with
    | some a,some b => decide (a ≠ b)
    | _,_ => false

def runOne (h : Memory) (q : Query) : Option Memory := do
  let ns ← values q.input
  let (id,t) ← collect h ns q.method (value q.size) (.primitive q.option.value)
  guard (q.assertions.all (observe t id))
  return t

def run (h : Memory) : Program → Option Memory
  | [] => some h
  | q::qs => (runOne h q).bind fun t => run t qs

def check (p : Program) := (run home p).isSome

end JsProof.Test262.IteratorProposalGroups
