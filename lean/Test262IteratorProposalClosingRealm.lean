import Test262IteratorProposalSteps
import Test262IteratorProposalGroups

/-! Default-derived iterator classes with typed next/return bodies.
Write a non-enumerable class method or an accessor on the prototype.
The observable method counters are represented by event counts.
All state is kept on the same event log across subsequent new calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalClosing
open Objects
open IteratorTrace (Cell Memory Response Registers root arrayProto stuck)
open IteratorProposalSteps (Error Step initial advanceFn accessFn closeFn
  event fail objectResult readResult returned history)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (V key)

inductive Next where
  | result (done : Bool) (value : Option Nat)
  | fault (op : Step)
  deriving Repr, Lean.ToExpr

inductive Return where
  | count
  | method (error : Error)
  | getter (error : Error)
  deriving Repr, Lean.ToExpr

structure Body where
  step : Next
  countsNext : Bool
  close : Return
  deriving Repr, Lean.ToExpr

def closeMember : Return → Descriptor
  | .getter _ => .accessor (some closeFn) none false true
  | _ => .data (.object closeFn) true false true

def install (b : Body) (o : Object) :=
  (o.put nextKey (.data (.object advanceFn) true false true)).put returnKey (closeMember b.close)

theorem members (b : Body) (o : Object) :
    (install b o).own nextKey = some (.data (.object advanceFn) true false true) ∧
    (install b o).own returnKey = some (closeMember b.close) := by
  rw [install,Object.own_put_other _ (show nextKey ≠ returnKey by decide)]
  exact ⟨Object.own_put _ _ _,Object.own_put _ _ _⟩

def define (b : Body) : Option (ObjectId × Memory) := do
  let (cls,t) ← IteratorShape.derive initial
  let proto ← IteratorShape.readPrototype t cls
  let o ← t.node proto
  return (cls,t.setNode proto (install b o))

def Defined (b : Body) (cls : ObjectId) (h : Memory) :=
  ∃ t p o, IteratorShape.Derived initial cls t ∧
    (∀ op : Calls Cell, Get op t cls (key "prototype") (.object cls) t.nodes.length
      (.normal (.object p),t)) ∧
    t.node p = some o ∧ h = t.setNode p (install b o)

theorem defined {b cls h} (ok : define b = some (cls,h)) : Defined b cls h := by
  unfold define at ok
  obtain ⟨⟨i,t⟩,heritage,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,present,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨t,p,o,IteratorShape.derived_iff.mp heritage,IteratorShape.readPrototype_ok read,present,rfl⟩

def next (b : Body) (h : Memory) : Response :=
  let t := if b.countsNext then event h "nextCount" else h
  match b.step with
  | .result done v =>
    objectResult t [(doneKey,.fresh (.primitive (.flag done))),
      (valueKey,.fresh ((v.map IteratorProposalSequence.value).getD .undef))]
  | .fault op => returned t op

def close (h : Memory) : Return → Response
  | .count => objectResult (event h "returnCount") []
  | .method e => fail (event h "returnCall") e
  | .getter e => fail (event h "returnGet") e

def hooks (b : Body) (i : ObjectId) : Assignment.Closing.Hooks Cell where
  callable _ fn := fn == advanceFn || fn == accessFn || fn == closeFn
  call fn self args h :=
    if args ≠ [] then stuck h
    else if fn = accessFn then
      match b.step with
      | .fault op => readResult h self op
      | _ => stuck h
    else if self ≠ .object i then stuck h
    else if fn = advanceFn then next b h
    else if fn = closeFn then close h b.close
    else stuck h

def context (b : Body) (i : ObjectId) : Iteration.Guard.Context Cell :=
  {IteratorInputs.context with hooks := hooks b i}

def machine (b : Body) (i : ObjectId) (r : Iteration.Record) :
    Iteration.Proposal.Group.Machine Registers := ⟨hooks b i,r,arrayProto,root⟩

theorem close_events (h : Memory) (r : Return) :
    history (close h r).2 = (match r with
      | .count => "returnCount"
      | .method _ => "returnCall"
      | .getter _ => "returnGet") :: history h := by
  cases r with
  | count => rfl
  | getter e | method e => cases e <;> rfl

end JsProof.Test262.IteratorProposalClosing
