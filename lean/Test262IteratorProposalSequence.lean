import Test262IteratorProposalFirst
import ObjectArrayFromWrites

/-! A finite numeric generator and the realm used for grouping.
One source and one helper are addressable at a time. Earlier heaps,
including all previously allocated objects, are preserved. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalSequence
open Objects
open GeneratorMeta (key V guarded)
open IteratorTrace (root arrayProto)
open IteratorSurface (globalId)
open IteratorPlan (hidden staticRead static_get)
open IteratorShape (functionProto ordinaryFunction)
open IteratorCrossBrand (genFn ownProto nextFn leaveFn)
open Iteration.Proposal (Cursor)

structure State where
  remaining : List Nat := []
  ended : Bool := false
  requests : Nat := 0
  returns : Nat := 0
  saved : Option Cursor := none
  arrays : List ObjectId := []
  invalid : Bool := false

abbrev Memory := Iteration.Helper.Memory State
abbrev Answer := Iteration.Helper.Answer State

def data (h : Memory) := h.extra.data
def save (h : Memory) (s : State) : Memory := {h with extra := {h.extra with data := s}}
def invalid (h : Memory) : Answer := (.typeError,save h {(data h) with invalid := true})

def arrayCtor := IteratorProposal.initial.nodes.length
def fromFn := arrayCtor + 1
def testFn := arrayCtor + 2

def home : Memory :=
  let before := IteratorProposal.initial
  let global := (before.node globalId).getD {}
  let h := before.setNode globalId (global.put (key "Array") (hidden arrayCtor))
  let ctor := IteratorPlan.ctorObject arrayProto (some functionProto)
  let ctor := (ctor.put (key "from") (hidden fromFn)).put (key "isArray") (hidden testFn)
  ⟨h.nodes ++ [ctor,ordinaryFunction,ordinaryFunction],⟨.suspendedStart,{}⟩⟩

def Read (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  ∀ ops : Calls (Iteration.Helper.Cell State),
    Get ops h i k (.object i) h.nodes.length (.normal v,h)

theorem initial :
    Read home globalId (key "Array") (.object arrayCtor) ∧
    Read home arrayCtor (key "from") (.object fromFn) ∧
    Read home arrayCtor (key "isArray") (.object testFn) ∧
    Read home genFn (key "prototype") (.object ownProto) :=
  ⟨static_get rfl,static_get rfl,static_get rfl,static_get rfl⟩

def generate (h : Memory) (ns : List Nat) : Option (ObjectId × Memory) := do
  guard (decide (staticRead h genFn (key "prototype") = some (.object ownProto)))
  let (i,t) := h.allocate {prototype := some ownProto}
  return (i,{t with extra := ⟨.suspendedStart,{remaining := ns}⟩})

def Generated (h : Memory) (ns : List Nat) (i : ObjectId) (t : Memory) :=
  Read h genFn (key "prototype") (.object ownProto) ∧ h.node i = none ∧
  t.node i = some {prototype := some ownProto} ∧
  t.extra = ⟨.suspendedStart,{remaining := ns}⟩ ∧
  ∀ k o, h.node k = some o → t.node k = some o

theorem generated {h ns i t} (ok : generate h ns = some (i,t)) : Generated h ns i t := by
  unfold generate at ok
  obtain ⟨_,found,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨static_get (of_decide_eq_true (guarded found)),h.allocate_fresh {prototype := some ownProto},
    h.node_allocate _,rfl,fun _ _ present => Heap.allocate_preserves present _⟩

def value (n : Nat) : V := .primitive (.number (.ofNat n))

def result (h : Memory) (v : V) (done : Bool) : Answer :=
  let fresh := IteratorResult.create h root v done
  (.normal (.object fresh.1),fresh.2)

def advance (h : Memory) : Answer :=
  let s := data h
  let s := {s with requests := s.requests+1}
  match s.remaining with
  | [] => result (save h {s with ended := true}) .undef true
  | n::ns => result (save h {s with remaining := ns}) (value n) false

def leave (h : Memory) : Answer :=
  let s := data h
  result (save h {s with remaining := [],ended := true,returns := s.returns+1}) .undef true

theorem produces {h : Memory} {n ns} (live : (data h).remaining = n::ns) :
    ∃ i t, advance h = (.normal (.object i),t) ∧ (data t).remaining = ns ∧
      (data t).requests = (data h).requests+1 ∧
      h.node i = none ∧ t.node i = some (IteratorResult.object root (value n) false) := by
  unfold advance
  dsimp only
  rw [live]
  exact ⟨_,_,rfl,rfl,rfl,h.allocate_fresh (IteratorResult.object root (value n) false),h.node_allocate _⟩

theorem finishes {h : Memory} (done : (data h).remaining = []) :
    ∃ i t, advance h = (.normal (.object i),t) ∧ (data t).ended = true ∧
      (data t).requests = (data h).requests+1 ∧
      h.node i = none ∧ t.node i = some (IteratorResult.object root .undef true) := by
  unfold advance
  dsimp only
  rw [done]
  exact ⟨_,_,rfl,rfl,rfl,h.allocate_fresh (IteratorResult.object root .undef true),h.node_allocate _⟩

def hooks (i : ObjectId) : Assignment.Closing.Hooks (Iteration.Helper.Cell State) where
  callable _ f := f == nextFn || f == leaveFn
  call f self args h :=
    if self = .object i ∧ args = [] then
      if f = nextFn then advance h else if f = leaveFn then leave h else invalid h
    else invalid h

def context (i : ObjectId) : Iteration.Guard.Context (Iteration.Helper.Cell State) :=
  ⟨hooks i,0,fun _ => none,fun h => (.undef,(invalid h).2)⟩

end JsProof.Test262.IteratorProposalSequence
