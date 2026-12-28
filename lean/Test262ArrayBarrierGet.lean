import Test262ArrayBarrierSetup

/-!
A successful path contains a non-strict write failure and a later
read of the retained accessor. Unknown dispatch and out-of-order
access leave an invalid phase, which no later operation can repair.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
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
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

def unsupported (h : Memory) : Reply := (.typeError,{h with extra := .unsupported})

def completed (h : Memory) (strict : Bool) (d : Datum) : Reply :=
  (if strict then .typeError else .normal (.primitive d),h)

def resized (g : Getters) (h : Memory) : Option (Memory × Snapshot) :=
  match step : Arrays.Barrier.attempt h source g.requested with
  | none => none
  | some t => some (t,⟨g.requested,forget h,forget t,recorded (Arrays.Barrier.evidence step)⟩)

theorem saved {g h t s} (ok : resized g h = some (t,s)) :
    s.n = g.requested ∧ s.before = forget h ∧ s.after = forget t := by
  unfold resized at ok
  split at ok
  · cases ok
  · cases ok
    exact ⟨rfl,rfl,rfl⟩

def shrink (g : Getters) (strict : Bool) (h : Memory) : Reply :=
  match h.extra with
  | .initial =>
    match resized g h with
    | none => unsupported h
    | some (t,s) => completed {t with extra:=.resized s} strict g.exit
  | _ => unsupported h

def retained (g : Getters) (h : Memory) : Reply :=
  match h.extra with
  | .resized step => (.normal (.primitive g.retained),{h with extra:=.consumed step})
  | _ => unsupported h

def call (g : Getters) (strict : Bool) : Calls Phase := fun fn self args h =>
  if fn = IteratorCells.Id.species ∧ self = .object arrayCtor ∧ args = [] then
    (.normal self,h)
  else if self = .object source ∧ args = [] then
    if fn = expected then shrink g strict h
    else if fn = control then retained g h
    else unsupported h
  else unsupported h

variable {g : Getters} {h t : Memory} {v : V} {strict : Bool}

theorem trigger_receiver (g : Getters) (strict : Bool) (h : Memory) :
    call g strict expected (.object source) [] h = shrink g strict h := rfl

theorem retained_receiver (g : Getters) (strict : Bool) (h : Memory) :
    call g strict control (.object source) [] h = retained g h := rfl

theorem shrink_result (ok : shrink g false h = (.normal v,t)) :
    v = .primitive g.exit ∧ shrink g true h = (.typeError,t) ∧
    ∃ s, t.extra = .resized s ∧ s.n = g.requested ∧ s.before = forget h ∧ s.after = forget t := by
  rw [shrink] at ok
  cases phase : h.extra <;> rw [phase] at ok
  · cases step : resized g h with
    | none => rw [step] at ok; cases ok
    | some result =>
      obtain ⟨u,s⟩ := result
      rw [step] at ok
      cases ok
      refine ⟨rfl,?_,s,rfl,saved (t:=u) step⟩
      rw [shrink,phase,step]
      rfl
  all_goals cases ok

theorem barrier_get {o e} (node : h.node source = some o)
    (own : o.own (indexKey g.fixed) = some (.accessor (some control) none e false))
    {s} (phase : h.extra = .resized s) :
    Get (call g strict) h source (indexKey g.fixed) (.object source) h.nodes.length
      (.normal (.primitive g.retained),{h with extra:=.consumed s}) := by
  have found := (Search.own (n:=0) node own).mono
    (Nat.lt_of_le_of_lt (Nat.zero_le source) (Heap.node_lt node))
  have path : Get (call g strict) h source (indexKey g.fixed) (.object source) h.nodes.length
      (call g strict control (.object source) [] h) := ⟨_,found,.getter⟩
  rw [retained_receiver,retained,phase] at path
  exact path
end JsProof.Test262.ArrayBarrier
