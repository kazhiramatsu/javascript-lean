import Test262ArrayHostSetup

/-!
The parameter-map distinction is unobservable here for a reason.
A successful extra write preserves both formal slots and length.
The two visible bindings remain coherent whether linked or detached.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHost
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (eq3 returned)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (numberProto objectCtor errorProto)
open ArrayDelete.Read (location)
open Defaults (Formal arity)
open ArraySearch (Method Ops Trail Request)
open ArraySearch.Gap (Replayed Plain)

def Coherent (x : V) (slot : Option Descriptor) :=
  ∀ linked, (Arguments.Binding.mk x linked).sync slot = ⟨x,linked⟩

theorem data_coherent (x : V) : Coherent x (some (.fresh x)) := by
  intro linked
  exact Arguments.sync_unchanged (fun _ => ⟨_,_,rfl⟩)

theorem mapped_fields {x : Datum} {k : Nat} {h : Memory} (ok : mapped x k = some h) :
    ∃ o, h.node source = some o ∧ o.own lengthKey = some (Arguments.size 2) ∧
      o.own (indexKey 0) = some (.fresh (.primitive x)) ∧
      o.own (indexKey 1) = some (.fresh (.object control)) ∧
      Coherent (.primitive x) (o.own (indexKey 0)) ∧
      Coherent (.object control) (o.own (indexKey 1)) ∧
      ∃ e c, o.own (indexKey k) = some (.data (.object expected) true e c) := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  have far := of_decide_eq_true (guarded valid)
  have write := OrdinaryIndex.put_iff.mp rest
  obtain ⟨_,_,_,o,e,c,eq,before,hit,slot,_,_,_,_,keep,_⟩ := write.commit.frame
  cases eq
  have first : (mappedStart x).node source = some (mappedNode x) := rfl
  rw [first] at before
  cases before
  have other {i} (lt : i < 2) : indexKey i ≠ indexKey k := by
    intro same
    have less := Nat.lt_of_lt_of_le lt far
    exact Nat.ne_of_lt less (Arrays.indexKey_injective (Nat.lt_trans less write.1) write.1 same)
  have len : o.own lengthKey = some (Arguments.size 2) := by
    rw [keep _ (Ne.symm (Arrays.indexKey_not_length write.1))]
    exact Arguments.initial_length ..
  have a : o.own (indexKey 0) = some (.fresh (.primitive x)) := by
    rw [keep _ (other (by decide))];rfl
  have b : o.own (indexKey 1) = some (.fresh (.object control)) := by
    rw [keep _ (other (by decide))];rfl
  exact ⟨o,hit,len,a,b,by rw [a];exact data_coherent _,
    by rw [b];exact data_coherent _,e,c,slot⟩

theorem nested_distinct (x y : Datum) :
    (nested x y).node control = some (Arguments.visible root []) ∧
    (nested x y).node source = some
      (Arguments.visible root [.primitive x,.object control,.primitive y,.object root]) ∧
    control ≠ root ∧ source ≠ control := ⟨rfl,rfl,by decide,by decide⟩
end JsProof.Test262.ArrayHost
