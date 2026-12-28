import Test262ArrayCutRealm

/-!
The high-index assignments are ordinary object writes, including
property names outside the array index range. Do not sample or build
the resulting dense interval.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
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

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

def Slice.width (s : Slice) := ArrayEdit.Slice.width s.size s.start s.stop

def Slice.request (s : Slice) : ArrayUpdate.Request :=
  ⟨.cut .slice,.object source,[num s.start,num s.stop]⟩

abbrev Slice.large (s : Slice) :=
  s.start ≤ ArraySearch.limit ∧ s.stop ≤ ArraySearch.limit ∧ s.size ≤ ArraySearch.limit ∧
    Arrays.maxLength < s.width

def begin := initial plain plain
def sliceKey := key "slice"

def Slice.run (s : Slice) : Option Memory := do
  guard (ArrayEdge.resolved begin "slice" sliceId)
  let h ← setValue begin source sliceKey (.object sliceId)
  let a ← setValue h source (indexKey s.first.1) (.primitive s.first.2)
  let b ← setValue a source (indexKey s.second.1) (.primitive s.second.2)
  let t ← setValue b source lengthKey (num s.size)
  guard (checkedField t source sliceKey (.object sliceId))
  guard (checkedField t source lengthKey (num s.size))
  guard (decide s.large)
  return t

def Assigns (h : Memory) (k : Key) (v : V) (t : Memory) :=
  Set IteratorCells.invoke h source k v (.object source) h.nodes.length (.normal true,t)

def Slice.Built (s : Slice) (t : Memory) :=
  ArrayEdge.resolved begin "slice" sliceId = true ∧
  (∃ h a b, Assigns begin sliceKey (.object sliceId) h ∧
    Assigns h (indexKey s.first.1) (.primitive s.first.2) a ∧
    Assigns a (indexKey s.second.1) (.primitive s.second.2) b ∧
    Assigns b lengthKey (num s.size) t) ∧
  Get IteratorCells.invoke t source sliceKey (.object source) t.nodes.length
    (.normal (.object sliceId),t) ∧
  checkedField t source lengthKey (num s.size) = true ∧ s.large

def overflow (t : Memory) : Reply :=
  (.throwValue (exception rangeProto t).1,(exception rangeProto t).2)

def Slice.Rejected (s : Slice) (t : Memory) :=
  s.Built t ∧ ArrayUpdate.Executes (ops ArrayCopy.inactive) t s.request (overflow t) 0 ∧
    freshError (overflow t).2 (exception rangeProto t).1 rangeProto = true

variable {s : Slice} {t : Memory}

theorem built (ok : s.run = some t) : s.Built t := by
  obtain ⟨_,method,rest⟩ := unpack ok
  obtain ⟨h,assignedMethod,rest⟩ := unpack rest
  obtain ⟨a,first,rest⟩ := unpack rest
  obtain ⟨b,second,rest⟩ := unpack rest
  obtain ⟨_,size,rest⟩ := unpack rest
  obtain ⟨_,found,rest⟩ := unpack rest
  obtain ⟨_,len,rest⟩ := unpack rest
  obtain ⟨_,valid,eq⟩ := unpack rest
  cases eq
  exact ⟨guarded method,⟨h,a,b,assigned assignedMethod,assigned first,assigned second,
    assigned size⟩,checked_get (guarded found),guarded len,of_decide_eq_true (guarded valid)⟩

theorem rejected (ok : s.run = some t) : s.Rejected t := by
  have ready := built ok
  obtain ⟨_,_,_,len,left,right,small,wide⟩ := ready
  exact ⟨built ok,ArrayEdit.Slice.overflowing (i:=source) (start:=s.start) (stop:=s.stop)
    small (measure ArrayCopy.inactive len small)
    (natural ArrayCopy.inactive t left) (natural ArrayCopy.inactive t right) wide
    (fun n big => (capacity ArrayCopy.inactive t big).1),
    (ArrayPrepare.identifies t rangeProto rangeProto).mpr rfl⟩

theorem no_elements (rejected : s.Rejected t) (budget : Nat) :
    ArrayUpdate.invoke (ops ArrayCopy.inactive) t s.request budget = some (overflow t) :=
  ArrayUpdate.invoke_iff.mpr ⟨_,rejected.2.1,Nat.zero_le budget⟩

theorem fresh_range (t : Memory) :
    ∃ i, (overflow t).1 = .throwValue (.object i) ∧ t.node i = none ∧
      (overflow t).2.node i = some {prototype:=some rangeProto} ∧
      ∀ j o, t.node j = some o → (overflow t).2.node j = some o := by
  obtain ⟨i,eq,new,hit,frame⟩ := ArrayPrepare.exception_fresh rangeProto t
  exact ⟨i,congrArg Completion.throwValue eq,new,hit,frame⟩
end JsProof.Test262.ArrayCut
