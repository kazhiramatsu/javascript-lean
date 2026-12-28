import Test262ArraySparseInspect

/-!
§23.1.3.24 and §23.1.3.25. The source compares the current
argument with obj[idx] before testing a seed or a neighbor.
Array lengths and valid indices fit exactly in binary64.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
inductive Previous where
  | absent
  | seed
  | neighbor (k : Nat)
  deriving Repr

def forward (supplied : Bool) (k : Nat) : Previous :=
  if k = 0 then (if supplied then .seed else .absent)
  else .neighbor (k - 1)

def backward (supplied : Bool) (k n : Nat) : Previous :=
  if k+1 = n ∧ supplied = true then .seed
  else if k+1 < n then .neighbor (k+1)
  else .absent

def previous (h : Memory) (right supplied : Bool) (i k : Nat) : Option Previous := do
  if !right then return forward supplied k
  let .primitive (.number v) ← Indexed.read h i lengthKey | none
  return backward supplied k (← Arrays.asLength v)

theorem last_position (k : Nat) : backward true k (k+1) = .seed :=
  ite_eq_left (And.intro rfl rfl)

theorem right_neighbor {k n : Nat} (inside : k+1 < n) (seed : Bool) :
    backward seed k n = .neighbor (k+1) := by
  have no : ¬ (k+1 = n ∧ seed = true) := fun bad => Nat.ne_of_lt inside bad.1
  rw [backward,ite_eq_right no,ite_eq_left inside]

theorem first_position : forward true 0 = .seed ∧ forward false 0 = .absent :=
  ⟨rfl,rfl⟩

theorem left_neighbor (k : Nat) (seed : Bool) : forward seed (k+1) = .neighbor k := by
  rw [forward,ite_eq_right (Nat.succ_ne_zero k),Nat.add_sub_cancel]

def testPrevious (h : Memory) (i : Nat) (old : V) : Previous → Option Bool
  | .absent => some false
  | .seed => do return GeneratorMeta.strict old (← Indexed.read h global seedKey)
  | .neighbor j => sameAt h i j old

def comparePair (h : Memory) (i k : Nat) (prev cur : V) (place : Previous) :
    Option Bool := do
  if let .absent := place then return false
  let same ← sameAt h i k cur
  if !same then return false
  testPrevious h i prev place

def fold (h : Memory) (right supplied fallback : Bool) (i k : Nat) (old cur : V) :
    Option Reply := do
  let place ← previous h right supplied i k
  let ok ← comparePair h i k old cur place
  return (.normal (if ok then cur else flag fallback),h)

variable {h : Memory} {i k : Nat} {old cur : V} {position : Previous}

theorem checked_pair (ok : comparePair h i k old cur position = some true) :
    sameAt h i k cur = some true ∧ testPrevious h i old position = some true := by
  cases position with
  | absent => cases ok
  | _ =>
    obtain ⟨b,same,rest⟩ := unpack ok
    cases b
    · cases rest
    exact ⟨same,rest⟩

theorem neighbor_reads {j} (ok : comparePair h i k old cur (.neighbor j) = some true) :
    ∃ x y, Get IteratorCells.invoke h i (indexKey k) (.object i) h.nodes.length
      (.normal x,h) ∧ GeneratorMeta.strict x cur = true ∧
      Get IteratorCells.invoke h i (indexKey j) (.object i) h.nodes.length
      (.normal y,h) ∧ GeneratorMeta.strict y old = true := by
  obtain ⟨current,prior⟩ := checked_pair ok
  obtain ⟨x,get,same⟩ := read_before_compare current
  obtain ⟨y,read,matchOld⟩ := read_before_compare (show sameAt h i j old = some true from prior)
  exact ⟨x,y,get,same,read,matchOld⟩

theorem seed_reads (ok : comparePair h i k old cur .seed = some true) :
    ∃ x y, Get IteratorCells.invoke h i (indexKey k) (.object i) h.nodes.length
      (.normal x,h) ∧ GeneratorMeta.strict x cur = true ∧
      Get IteratorCells.invoke h global seedKey (.object global) h.nodes.length
      (.normal y,h) ∧ GeneratorMeta.strict old y = true := by
  obtain ⟨current,prior⟩ := checked_pair ok
  obtain ⟨x,get,same⟩ := read_before_compare current
  obtain ⟨y,read,done⟩ := unpack prior
  exact ⟨x,y,get,same,Indexed.get_data read _,Option.some.inj done⟩
end JsProof.Test262.ArraySparse
