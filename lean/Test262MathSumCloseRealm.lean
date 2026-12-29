import Test262MathSumArray
import ObjectIteratorMoves

/-!
Typed failure and IteratorClose on one record. The iterable method, the captured next, the return method and both poisoning hooks all have distinct receivers and effects. The counts are natural action counts. Source assertions compare their concrete projections as Number values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumClose
open JsProof.Values JsProof.Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open IteratorResult (doneKey valueKey)
open MathSum (State Fold box)

structure Counts where
  coercions : Nat
  nextCalls : Nat
  returnCalls : Nat
  deriving DecidableEq, Repr

def Counts.next (c : Counts) : Counts := {c with nextCalls := c.nextCalls+1}
def Counts.closed (c : Counts) : Counts := {c with returnCalls := c.returnCalls+1}
def Counts.touched (c : Counts) : Counts := {c with coercions := c.coercions+1}

abbrev Memory := Heap Counts

def poisoned : Objects.Value := .object 6
def valueOfKey := Key.string [118,97,108,117,101,79,102]
def toStringKey := Key.string [116,111,83,116,114,105,110,103]

def poisonObject : Object :=
  {prototype := some 0,properties := [(valueOfKey,.fresh (.object 4)),(toStringKey,.fresh (.object 5))]}

def receiver : Object :=
  {prototype := some 0,properties := [(.symbol 0,.fresh (.object 10))]}

def iterator : Object :=
  {prototype := some 0,properties := [
    (Keyed.Constructor.nextKey,.fresh (.object 11)),(returnKey,.fresh (.object 12))]}

def result : Object :=
  {prototype := some 0,properties := [(doneKey,.fresh (.primitive (.flag false))),
    (valueKey,.fresh poisoned)]}

/-- Project the bindings and objects to keys reached by these calls.
    0–3 are Object.prototype, Iterator.prototype, ArrayIteratorPrototype
    and a default array iterator. The remaining slots hold functions,
    the poisoned and empty values, iterable, iterator and its methods. -/
def realm (c : Counts) : Memory :=
  ⟨[{},{prototype := some 0},{prototype := some 1},{prototype := some 2},
      {},{},poisonObject,{prototype := some 0},receiver,iterator,{},{},{}],c⟩

def updated (h : Memory) (f : Counts → Counts) : Memory := {h with extra := f h.extra}

def make (o : Object) (h : Memory) : Outcome Counts Objects.Value :=
  let (i,t) := h.allocate o
  (.normal (.object i),t)

def poisonCall (h : Memory) : Outcome Counts Objects.Value :=
  let (i,t) := (updated h .touched).allocate {prototype := some 0}
  (.throwValue (.object i),t)

def dispatch : Calls Counts
  | 10,.object 8,[],h => (.normal (.object 9),h)
  | 11,.object 9,[],h => make result (updated h .next)
  | 12,.object 9,[],h => make {prototype := some 0} (updated h .closed)
  | 4,.object 6,[],h | 5,.object 6,[],h => poisonCall h
  | _,_,_,h => (.typeError,h)

def hooks : Hooks Counts :=
  ⟨dispatch,fun _ i => decide (i=4 ∨ i=5 ∨ i=10 ∨ i=11 ∨ i=12)⟩

def record : Iteration.Record := ⟨9,.object 11⟩
def afterNext (c : Counts) := ((updated (realm c) .next).allocate result).2
def last (c : Counts) := ((updated (afterNext c) .closed).allocate {prototype := some 0}).2

theorem live_poison (c : Counts) :
    Get dispatch (realm c) 6 valueOfKey poisoned 1 (.normal (.object 4),realm c) ∧
    Get dispatch (realm c) 6 toStringKey poisoned 1 (.normal (.object 5),realm c) ∧
    (∀ i, i = 4 ∨ i = 5 → dispatch i poisoned [] (realm c) = poisonCall (realm c)) ∧
    (poisonCall (realm c)).2.extra = c.touched := by
  refine ⟨get_iff.mpr rfl,get_iff.mpr rfl,?_,rfl⟩
  rintro i (rfl|rfl) <;> rfl

def input : Objects.Value → MathSum.Next
  | .primitive (.number n) => .number n
  | _ => .other

structure Interrupt (c : Counts) : Prop where
  registered : Spread.acquire (Iteration.operations hooks true 8 0) (realm c) = .ready record (realm c)
  moved : Iteration.Moved hooks true record (realm c) (.item poisoned,afterNext c)
  advanced : (afterNext c).extra = c.next
  rejected : MathSum.step 0 .minusZero (input poisoned) = .close .type
  method : Get dispatch (afterNext c) 9 returnKey (.object 9) 1 (.normal (.object 12),afterNext c)
  called : dispatch 12 (.object 9) [] (afterNext c) = (.normal (.object 14),last c)
  closed : Closed (A:=Number) hooks (afterNext c) 9 .typeError (.typeError,last c)
  effect : (last c).extra = c.next.closed

theorem interrupt (c : Counts) : Interrupt c :=
  ⟨rfl,Iteration.step_iff.mp rfl,rfl,MathSum.invalid (by decide) _,
   get_iff.mpr rfl,rfl,close_iff.mp rfl,rfl⟩

theorem only_next_and_return (c : Counts) : (last c).extra.coercions = c.coercions ∧
    (last c).extra.nextCalls = c.nextCalls+1 ∧ (last c).extra.returnCalls = c.returnCalls+1 :=
  ⟨rfl,rfl,rfl⟩

theorem pending_type_error {ops : Hooks Counts} {h : Memory} {i}
    (closed : Closed (A:=Number) ops h i .typeError out) :
    out.1 = .typeError ∧ ∃ action, Get ops.call h i returnKey (.object i) h.nodes.length action ∧
      out.2 = (Assignment.Closing.invoke ops i action).2 := by
  obtain ⟨action,read,rfl⟩ := closed
  exact ⟨rfl,action,read,rfl⟩

end JsProof.Test262.MathSumClose
