import Test262ArrayCopyInvoke

/-!
Separate assignment, inherited method lookup, result inspection and a
second call. The second receiver has a throwing own constructor getter.
The declared species constructor and the throwing getter use distinct
identities. Only normal completion permits the check to continue.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

def ctor := key "constructor"
def address := IteratorCells.speciesKey
def prepare (h : Memory) : Option Memory := do
  let t ← setValue h source ctor (.object expected)
  guard (checkedField t source ctor (.object expected))
  let u ← setValue t expected address (.object speciesId)
  guard (checkedField u expected address (.object speciesId))
  return u

def original (xs : Elements) (a : Call) := initial a.method (literal xs) plain plain

def first (xs : Elements) (a : Call) : Option (ObjectId × Memory) := do
  let h ← prepare (original xs a)
  guard (method a.method h source)
  let (result,t) ← normal (range .plain inactive) h a (.object source)
  guard (checkedField t arrayCtor (key "prototype") (.object arrayProto))
  return (result,t)

def install (h : Memory) (ys : Elements) : Option Memory := do
  let (b,t) := h.allocate (literal ys)
  let u ← ArrayIncludes.define t b ctor
  let o ← u.node b
  guard (decide (o.own ctor = some (.accessor (some t.nodes.length) none false false)))
  return u

def second (h : Memory) (ys : Elements) (b : Call) : Option (ObjectId × Memory) := do
  let u ← install h ys
  guard (method b.method u h.nodes.length)
  normal (range .plain (barrier h.nodes.length (h.nodes.length+1))) u b (.object h.nodes.length)

def species (xs : Elements) (a : Call) (ys : Elements) (b : Call) : Bool :=
  (first xs a).any fun r => (second r.2 ys b).isSome

structure First (xs : Elements) (a : Call) (i : ObjectId) (t : Memory) : Prop where
  result : ∃ h, prepare (original xs a) = some h ∧
    Get IteratorCells.invoke h source (key a.method.text) (.object source) h.nodes.length
      (.normal (.object methodId),h) ∧ Produced (range .plain inactive) h a (.object source) i t
  prototype : ∃ o, t.node i = some o ∧ o.prototype = some arrayProto ∧
    Get IteratorCells.invoke t arrayCtor (key "prototype") (.object arrayCtor) t.nodes.length
      (.normal (.object arrayProto),t)

structure Second (h : Memory) (ys : Elements) (b : Call) (i : ObjectId) (t : Memory) : Prop where
  result : ∃ u, install h ys = some u ∧
    Get IteratorCells.invoke u h.nodes.length (key b.method.text) (.object h.nodes.length)
      u.nodes.length (.normal (.object methodId),u) ∧
    Produced (range .plain (barrier h.nodes.length (h.nodes.length+1))) u b (.object h.nodes.length) i t

variable {h t : Memory} {xs ys : Elements} {a b : Call} {i : ObjectId}

theorem prepared (ok : prepare h = some t) :
    ∃ u, Set IteratorCells.invoke h source ctor (.object expected) (.object source) h.nodes.length
        (.normal true,u) ∧
      Get IteratorCells.invoke u source ctor (.object source) u.nodes.length
        (.normal (.object expected),u) ∧
      Set IteratorCells.invoke u expected address (.object speciesId) (.object expected)
        u.nodes.length (.normal true,t) ∧
      Get IteratorCells.invoke t expected address (.object expected) t.nodes.length
        (.normal (.object speciesId),t) := by
  obtain ⟨_,one,ok⟩ := unpack ok
  obtain ⟨_,seen,ok⟩ := unpack ok
  obtain ⟨_,two,ok⟩ := unpack ok
  obtain ⟨_,seen2,last⟩ := unpack ok
  cases last
  exact ⟨_,assigned one,checked_get (guarded seen),assigned two,checked_get (guarded seen2)⟩

theorem checked_first (ok : first xs a = some (i,t)) : First xs a i t := by
  obtain ⟨_,prep,ok⟩ := unpack ok
  obtain ⟨_,access,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
  obtain ⟨_,check,last⟩ := unpack ok
  cases last
  have made := normal_iff.mp ran
  obtain ⟨_,o,node,proto⟩ := identity made
  exact ⟨⟨_,prep,checked_get (guarded access),made⟩,o,node,proto,checked_get (guarded check)⟩

theorem checked_second (ok : second h ys b = some (i,t)) : Second h ys b i t := by
  obtain ⟨_,prep,ok⟩ := unpack ok
  obtain ⟨_,access,ok⟩ := unpack ok
  exact ⟨_,prep,checked_get (guarded access),normal_iff.mp ok⟩

theorem installed_throw (ok : install h ys = some t) :
    ∃ o, t.node h.nodes.length = some o ∧
      o.own ctor = some (.accessor (some (h.nodes.length+1)) none false false) ∧
      (range .plain (barrier h.nodes.length (h.nodes.length+1))).edit.base.get t
        h.nodes.length ctor = some (raise testProto t) := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,node,ok⟩ := unpack ok
  obtain ⟨_,check,last⟩ := unpack ok
  cases last
  have desc := of_decide_eq_true (guarded check)
  simp only [List.length_append,List.length_cons,List.length_nil] at desc
  refine ⟨_,node,desc,?_⟩
  apply get_iff.mp
  have nonzero := Heap.node_lt node
  have positive := Nat.lt_of_le_of_lt (Nat.zero_le _) nonzero
  refine ⟨_,Search.mono (fuel:=1) (.own node desc) positive,?_⟩
  have abrupt : barrier h.nodes.length (h.nodes.length+1) (h.nodes.length+1)
      (.object h.nodes.length) [] t = raise testProto t := ite_eq_left ⟨rfl,rfl,rfl⟩
  rw [← abrupt]
  exact .getter

theorem both (ok : species xs a ys b = true) :
    ∃ i u j v, First xs a i u ∧ Second u ys b j v := by
  unfold species at ok
  cases l : first xs a with
  | none => rw [l] at ok;cases ok
  | some p =>
    obtain ⟨_,u⟩ := p
    rw [l] at ok
    change (second u ys b).isSome = true at ok
    cases r : second u ys b with
    | none => rw [r] at ok;cases ok
    | some p =>
      obtain ⟨_,_⟩ := p
      exact ⟨_,_,_,_,checked_first l,checked_second r⟩
end JsProof.Test262.ArrayCopy
