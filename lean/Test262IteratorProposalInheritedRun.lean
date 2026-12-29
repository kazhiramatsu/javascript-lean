import Test262IteratorProposalInheritedClasses

/-! Invoke the next function installed by this subclass. The
parent's inherited return method shares a counter across receivers.
The last event list must consist solely of the steps taken up to the
observed abrupt completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalInherited
open Objects
open IteratorTrace (Memory Cell Registers data nextFn)
open IteratorProposalSteps (Step Error advanceFn closeFn accessFn history events)
open IteratorProposalClosing (Frame Invocation Body counter observe)
open IteratorPlan (staticRead)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.Proposal.Group (Machine resume)

structure Test where
  className : String
  start : Invocation
  error : Error
  calls : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  leaves : List Declaration
  tests : List Test
  deriving Repr, Lean.ToExpr

def Leaf.body (leaf : Leaf) : Body := ⟨.fault leaf.decl.code,false,.count⟩

def hooks (leaf : Leaf) (i : ObjectId) : Assignment.Closing.Hooks Cell where
  callable _ fn := fn == leaf.fn || fn == closeFn || fn == accessFn
  call fn self args h :=
    if fn = leaf.fn then
      (IteratorProposalClosing.hooks leaf.body i).call advanceFn self args h
    else if fn = closeFn ∨ fn = accessFn then
      (IteratorProposalClosing.hooks leaf.body i).call fn self args h
    else IteratorTrace.stuck h

def machine (leaf : Leaf) (f : Frame) : Machine Registers :=
  {IteratorProposalClosing.machine leaf.body f.source f.record with hooks := hooks leaf f.source}

def linked (leaf : Leaf) (f : Frame) (t : Memory) :=
  decide (f.record.iterator = f.source ∧ f.record.method = .object leaf.fn ∧
    staticRead t f.source returnKey = some (.object closeFn) ∧
    staticRead t f.helper nextKey = some (.object nextFn))

def ended (h : Memory) : Bool :=
  match h.extra.phase with
  | .completed => true
  | _ => false

def clean (h : Memory) (leaf : Leaf) (u : Memory) (n : Nat) :=
  decide ((data u).invalid = false ∧ ended u = true ∧
    history u = events leaf.decl.code ++ history h ∧
    counter h .close = counter u .close ∧ counter u .close = n)

def runOne (table : Table) (h : Memory) (q : Test) : Option Memory := do
  let leaf ← table.lookup q.className
  let (f,t) ← IteratorProposalClosing.begin leaf.body leaf.ctor h q.start
  guard (linked leaf f t)
  let (none,status,u) ← resume (machine leaf f) 2 t f.saved .next | none
  guard (clean h leaf u q.calls)
  guard (observe (.throws q.error) (status,u))
  return u

def run (table : Table) (h : Memory) : List Test → Option Memory
  | [] => some h
  | q::qs => (runOne table h q).bind fun t => run table t qs

def execute (p : Program) : Option Memory := do
  let (cls,h) ← base
  let (table,t) ← classes cls h p.leaves
  run table t p.tests

def check (p : Program) := (execute p).isSome

end JsProof.Test262.IteratorProposalInherited
