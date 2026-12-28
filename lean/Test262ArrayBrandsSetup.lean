import Test262ArrayBrandsSyntax
import ObjectIndexedWrites

/-!
Project just the accessed bindings. The String instance receives
its own immutable indexed descriptors and length before adding a
later property to the prototype. JSON starts with its symbol tag.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBrands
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
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (stringProto objectCtor)
open ArrayInherited (lookup)
open ArrayCallback (Event Executes)

def textId := 25
def stringCtor := 26

def environment (m : Method) (o : Object) : Memory :=
  let h := installed m o plain plain
  let parent := ({} : Object).put (key "toString") (.data (.object textId) true false true)
  let obj := plain.put (key "prototype") (.data (.object root) false false false)
  let sp := IteratorCells.stringPrototype.put lengthKey (.data (num 0) false false false)
  let h := ((h.setNode root parent).setNode objectCtor obj).setNode stringProto sp
  let h := (h.allocate {prototype:=some functionProto}).2
  (h.allocate (plain.put (key "prototype") (.data (.object stringProto) false false false))).2

def box (s : Text) := Assign.wrapper IteratorCells.wrappers.wrapperPrototype (.primitive (.text s))

def branded := plain.put Tagging.tagKey (.data (str "JSON") false false true)

def setup (m : Method) : Receiver → Option Memory
  | .boxed s k v => do
    guard (decide (s.length ≤ k))
    let o ← box s
    let h := environment m o
    guard (checkedField h stringCtor (key "prototype") (.object stringProto))
    OrdinaryIndex.put IteratorCells.invoke h stringProto k (.primitive (.text v))
  | .json n k x => do
    let h ← setValue (environment m branded) source lengthKey (num n)
    OrdinaryIndex.put IteratorCells.invoke h source k (.primitive x)

variable {m : Method} {s v : Text} {h : Memory} {n k : Nat} {x : Datum}

theorem installed_box (ok : setup m (.boxed s k v) = some h) :
    s.length ≤ k ∧ ∃ o, box s = some o ∧ h.node source = some o ∧
      OrdinaryIndex.Stored IteratorCells.invoke (environment m o) stringProto k
        (.primitive (.text v)) h ∧
      ∀ key, o.own key = StringIndex.own s (StringIndex.base (some stringProto) s) key := by
  rw [setup] at ok
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨o,boxed,rest⟩ := unpack rest
  obtain ⟨_,_,write⟩ := unpack rest
  have put := OrdinaryIndex.put_iff.mp write
  obtain ⟨_,_,_,_,_,_,eq,_,_,_,_,_,_,other,_⟩ := put.commit.frame
  cases eq
  have initial : (environment m o).node source = some o := rfl
  exact ⟨of_decide_eq_true (guarded valid),o,boxed,
    (other source (by decide)).trans initial,put,StringIndex.wrapper boxed⟩

theorem receiver_own (ok : setup m (.boxed s k v) = some h) {i} (hit : i < s.length) :
    ∃ o, h.node source = some o ∧ o.own (indexKey i) = some (StringIndex.data s[i]) := by
  obtain ⟨out,o,_,found,put,all⟩ := installed_box ok
  have small := Nat.le_of_lt (Nat.lt_of_le_of_lt out put.1)
  refine ⟨o,found,?_⟩
  rw [all,StringIndex.own,StringIndex.base_separate small _ i hit]
  exact (StringIndex.property_iff small).mpr ⟨i,hit,rfl,rfl⟩

theorem receiver_length (ok : setup m (.boxed s k v) = some h) :
    Get IteratorCells.invoke h source lengthKey (.object source) h.nodes.length
      (.normal (num s.length),h) := by
  obtain ⟨_,o,_,found,_,all⟩ := installed_box ok
  have length : o.own lengthKey = some (.data (num s.length) false false false) := by
    rw [all]
    rfl
  have hit := (Search.own (n:=0) found length).mono
    (Nat.lt_of_le_of_lt (Nat.zero_le source) (Heap.node_lt found))
  exact ⟨_,hit,.data⟩

theorem installed_json (ok : setup m (.json n k x) = some h) :
    ∃ t, Set IteratorCells.invoke (environment m branded) source lengthKey (num n)
      (.object source) (environment m branded).nodes.length (.normal true,t) ∧
      OrdinaryIndex.Stored IteratorCells.invoke t source k (.primitive x) h := by
  rw [setup] at ok
  obtain ⟨_,first,next⟩ := unpack ok
  exact ⟨_,assigned first,OrdinaryIndex.put_iff.mp next⟩
end JsProof.Test262.ArrayBrands
