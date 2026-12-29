import Test262TypedNaNCopyBytes
import Test262TypedRangeRealm
import ObjectTypedRangeLanes
import Test262TypedSearch

/-!
The two byte views of copyWithin share one backing block. The first
half is untouched, and every copied byte in the second half agrees
with its original in the post-state. No NaN payload is selected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits floats)
open TypedArraySetup (factories tracks)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedArrayStates (firstId secondId bufferId)
open TypedStaticStore (record layout)
open TypedArrays.Ranges (copy copy_placed Runs runs_iff)
open TypedArrayIndex (Valid)

def total := count * 2
def split : ArrayRange.Copy := ⟨0,count,count⟩

def ready := Runs (TypedRange.machine .numeric total) TypedRange.start
  (.copyWithin (num count) (num 0) .undef)
  (.normal (.copyWithin split total),TypedRange.start)

theorem planned : ready := runs_iff.mp (by kernel_rfl)

def afterCopy (e : Element) (f : Factory) (h : Bytes) :=
  copy (record total e f).view split total h

theorem preserved (e : Element) (f : Factory) (h : Bytes) :
    Equal (left (count*e.bytes)) (right (count*e.bytes) f) (count*e.bytes) (afterCopy e f h) := by
  apply equal (first _) (last _ _)
  intro i hit
  have step := copy_placed (record total e f).view split total h
  have keep : afterCopy e f h bufferId i = h bufferId i := by
    apply step.outside
    right
    left
    change i < 0+count*e.bytes+0
    rw [Nat.zero_add]
    exact hit
  have give : afterCopy e f h bufferId (0+count*e.bytes+i) = h bufferId (0+0*e.bytes+i) :=
    step.inside i (Nat.zero_le _) (by rw [Nat.zero_add];exact hit)
  rw [Nat.zero_add,Nat.zero_mul,Nat.zero_add] at give
  rw [Nat.zero_add,keep,give]

structure Within (e : Element) (f : Factory) (le : Bool) : Prop where
  built : TypedArraySetup.Built (.via total) e f
  length : (record total e f).length = some total
  capacity : (record total e f).capacity = .live (count*e.bytes + count*e.bytes)
  method : ∀ cap, TypedRange.Lookup "copyWithin" TypedRange.method (layout total e f) cap
  writes : ∃ log, Writes (record total e f) le 0 (column count) (column count) [] log ∧
    (∃ pick, Admits pick log) ∧
    ∀ pick : Encoding, Admits pick log →
      (∀ i, i < count → Valid (record total e f) (.ofNat i) i ∧
       (Snapshot.mk (record total e f) le (replay pick log)).value i = .primitive nan) ∧ ready ∧
       Equal (left (count*e.bytes)) (right (count*e.bytes) f) (count*e.bytes)
         (afterCopy e f (replay pick log))

theorem within {e : Element} {f : Factory} {flags : Features}
    (is : Float e) (selected : f ∈ factories .mutable flags) (le : Bool) :
    Within e f le := by
  have len := TypedStaticStore.length (n:=total) (by decide) e f
  have norm : Normalized (record total e f).view.element (column count) (column count) :=
    is.normalized count
  obtain ⟨log,writes⟩ := norm.written (w:=record total e f) le 0 []
  refine ⟨TypedArraySetup.built (TypedStaticStore.sized e (by decide)) selected,len,
    (by change TypedArrays.Capacity.live ((count+count)*e.bytes) = _; rw [Nat.add_mul]),
    TypedRange.copy_lookup _,log,writes,⟨_,writes.admits⟩,fun pick allowed =>
    ⟨?_,planned,preserved e f _⟩⟩
  intro i hit
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le hit (by decide : count ≤ 10))
  have read := writes.read allowed (nan_at hit)
  rw [Nat.zero_add] at read
  exact ⟨key.valid _ _ len (Nat.lt_of_lt_of_le hit (by decide : count ≤ total)),read⟩
end JsProof.Test262.TypedNaNCopy
