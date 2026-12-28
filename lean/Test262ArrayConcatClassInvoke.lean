import Test262ArrayConcatClassConstruct

/-!
The base instance has no array brand, even though the body invoked the
intrinsic constructor. Neither the class constructor nor a custom species
is consulted by the result allocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatClass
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcatCreate (protoKey resolved Resolved resolved_ok)
open Arguments.Apply (callArray Called)

def brand (h : Memory) (i : Nat) : Option (Outcome State Bool) :=
  if i = selfId then some (.normal false,h) else none

def ops := ArrayConcatItems.build brand ArrayCopy.inactive

theorem simple_result (h : Memory) :
    ops.range.edit.allocate h selfId 0 = IteratorCells.species.fresh h 0 :=
  ArraySpecies.non_array (ops:=ArrayConcatItems.species brand) (id:=selfId) (h:=h) (t:=h)
    rfl 0

def ordinary (h : Memory) := checkedField h selfId spreadKey .undef

theorem unspread (h : Memory) (checked : ordinary h = true) :
    ArrayConcat.segment ops h (.object selfId) =
      some (.normal (.item (.object selfId)),h) := by
  apply ArrayConcat.unspread
  have read : ops.range.edit.base.get h selfId (.symbol ops.spreadSymbol) =
      some (.normal .undef,h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true checked) ArrayCopy.inactive)
  rw [ArrayConcat.default_brand read]
  rfl

def Program.args (p : Program) := p.items.map Value.primitive

def Program.invoke (p : Program) (h : Memory) : Option (Nat × Memory) := do
  guard (resolved h && checkedField h methodId (key "call") (.object callId))
  guard (checkedField h global objKey (.object selfId))
  let (.normal (i,j),t) ← ArrayConcat.beginCall ops h (.object selfId) | none
  guard (decide (i = selfId))
  guard (ordinary t)
  let (.normal (.object k),u) ← ArrayConcat.visit ops j 15 t 0 (.object i :: p.args) | none
  guard (decide (k=j ∧ selfId ≠ k))
  return (k,← bind u resultKey k)

def Program.Invoked (p : Program) (h : Memory) (k : Nat) (z : Memory) :=
  Resolved h ∧ Reads h methodId (key "call") (.object callId) ∧
    Reads h global objKey (.object selfId) ∧ selfId ≠ k ∧ Reads z global resultKey (.object k) ∧
    ∃ t u n, IteratorCells.species.fresh h 0 = some (Completion.normal k,t) ∧
      ArrayConcat.segment ops t (.object selfId) =
        some (Completion.normal (ArrayConcat.Chunk.item (.object selfId)),t) ∧
      ArrayConcat.Executes ops h (.object selfId) p.args (.normal (.object k),u) n ∧
      bind u resultKey k = some z

theorem invoked {p : Program} {h k z} (ok : p.invoke h = some (k,z)) : p.Invoked h k z := by
  obtain ⟨_,methods,ok⟩ := unpack ok
  obtain ⟨_,input,ok⟩ := unpack ok
  obtain ⟨⟨status,t⟩,beginCall,ok⟩ := unpack ok
  cases status with
  | normal ids =>
    obtain ⟨i,j⟩ := ids
    obtain ⟨_,self,ok⟩ := unpack ok
    obtain ⟨_,off,ok⟩ := unpack ok
    obtain ⟨⟨result,u⟩,visit,ok⟩ := unpack ok
    cases result with
    | normal v =>
      cases v with
      | object l =>
        obtain ⟨_,pair,ok⟩ := unpack ok
        obtain ⟨_,decl,ok⟩ := unpack ok
        cases ok
        obtain rfl := of_decide_eq_true (guarded self)
        obtain ⟨rfl,diff⟩ := of_decide_eq_true (guarded pair)
        obtain ⟨meth,call⟩ := Bool.and_eq_true_iff.mp (guarded methods)
        obtain ⟨n,done,_⟩ := (ArrayConcat.visit_iff (Nat.zero_le _)).mp visit
        refine ⟨resolved_ok meth,checked_get call,checked_get (guarded input),diff,bound decl,
          t,u,n,?_,unspread t (guarded off),.run beginCall done,decl⟩
        obtain ⟨_,box,made⟩ := ArrayConcat.begin_iff.mp beginCall
        cases box
        rw [← simple_result]
        exact made
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayConcatClass
