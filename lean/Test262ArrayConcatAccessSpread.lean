import Test262ArrayConcatAccessConstructor

/-!
In the argument-getter branch the empty receiver is processed first,
including a missing symbol read and a zero length. The intrinsic length
and brand operations between these reads have no observable effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatAccess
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
open ArrayConcatItems (arguments)

def ready (h : Memory) : Site → Bool
  | .receiver .. => true
  | .argument => checkedField h expected spreadKey .undef && checkedField h expected lengthKey (num 0)

def inspect (l : Names) (s : Site) (h : Memory) : Option Memory := do
  guard (ready h s)
  guard (hasGetter h s.flagId spreadKey symbolGetter)
  let t ← emit l.symbolLabel h
  guard (checkedField (s.between h t) s.arrayId lengthKey (num 0))
  return t

def Inspected (l : Names) (s : Site) (h t : Memory) :=
  Called l h s.flagId spreadKey symbolGetter t ∧
  ArrayConcat.segment l.ops h (.object s.arrayId) =
    some (Completion.normal (ArrayConcat.Chunk.spread s.arrayId 0),s.between h t) ∧
  ArrayConcat.segment l.ops (s.between h t) s.arg =
    some (Completion.normal (ArrayConcat.Chunk.item s.arg),t)

set_option exponentiation.threshold 4096

theorem measured {l : Names} {h i}
    (zero : checkedField h i lengthKey (num 0) = true) :
    ArrayEdit.measure l.ops.range.edit h i = some (.normal (.natural 0),h) := by
  have read : l.ops.range.edit.base.get h i lengthKey = some (.normal (num 0),h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true zero) l.call)
  rw [ArrayEdit.measured read]
  rfl

theorem inspected {l s h t} (ok : inspect l s h = some t) : Inspected l s h t := by
  obtain ⟨_,before,ok⟩ := unpack ok
  obtain ⟨_,descriptor,ok⟩ := unpack ok
  obtain ⟨u,effect,ok⟩ := unpack ok
  obtain ⟨_,length,ok⟩ := unpack ok
  cases ok
  have hit : Called l h s.flagId spreadKey symbolGetter t :=
    called (Or.inr rfl) (guarded descriptor) effect
  refine ⟨hit,?_⟩
  have read : l.ops.range.edit.base.get h s.flagId (.symbol l.ops.spreadSymbol) =
      some (.normal .undef,t) := get_iff.mp hit.2
  have size := measured (l:=l) (guarded length)
  cases s with
  | receiver =>
    exact ⟨ArrayConcat.Order.empty (ops:=l.ops) (id:=source) (u:=t) (after:=t) read rfl size,rfl⟩
  | argument =>
    have see : l.ops.range.edit.base.get h expected (.symbol l.ops.spreadSymbol) =
        some (.normal .undef,h) :=
      get_iff.mp (Indexed.get_data (of_decide_eq_true
        (Bool.and_eq_true_iff.mp (guarded before)).1) l.call)
    exact ⟨ArrayConcat.Order.empty (ops:=l.ops) (id:=expected) (u:=h) (after:=h) see rfl size,
      ArrayConcat.Order.whole (ops:=l.ops) (id:=control) (u:=t) read rfl⟩
end JsProof.Test262.ArrayConcatAccess
