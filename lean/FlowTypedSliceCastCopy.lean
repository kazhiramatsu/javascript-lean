import FlowTypedSliceCastEntry
import FlowTypedStorageFill
import FlowTypedStorageIndexed
import FlowTypedSetSameResizeSeed

/-! Index the source against each live intermediate store. The matching
indexed setter supplies the next store. The byte-level replay, length
test, final indexed reads and source buffer frame use that final store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCastComposition
open TypedSliceCast
open TypedSpecies (sourceBuffer outputBuffer resultId customId original selection)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory address projection)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {p : TypedSliceCast.Program} {k alt : Element} {f : Factory} {le : Bool}
  {a b : Witness} {h t : Bytes} {n i : Nat}
open TypedSetSameResizeComposition (Assigned assigned_iff)
open TypedSetCopyComposition (read read_iff)
open TypedStorage (Written written_iff Indexed indexed_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedSetCopy (slots)
open ByteConversions (Column)
open Objects.Assign (indexKey)
variable {x : Values.Datum} {xs : Column}

def Load (a : Witness) (le : Bool) (i : Nat) (x : Values.Datum) (h : Bytes) :=
  ∀ (S : Type) (call : Objects.Calls S) (heap : Objects.Heap S) (fuel : Nat),
    TypedStorage.Read call ⟨a,le,h⟩ heap (indexKey i) (.object a.id) fuel
      (.normal (.primitive x)) heap

theorem load_iff : Load a le i x h ↔ Gets a le i x h :=
  ⟨fun run S call heap fuel => TypedStorage.read_iff.mp (run S call heap fuel),
    fun ok S call heap fuel => TypedStorage.read_iff.mpr (ok S call heap fuel)⟩

def Round (a b : Witness) (le : Bool) : Nat → Column → Bytes → Bytes → Prop
  | _,[],h,t => h = t
  | i,x::xs,h,t =>
    Load a le i x h ∧ ∃ u, Assigned b le i x h u ∧ Round a b le (i+1) xs u t

theorem round_iff : Round a b le i xs h t ↔ Cycle a b le i xs h t := by
  induction xs generalizing i h with
  | nil =>
    rw [Round]
    constructor
    · rintro rfl; exact .nil
    · intro ok; cases ok; rfl
  | cons x xs ih =>
    rw [Round,load_iff]
    constructor
    · rintro ⟨get,_,put,next⟩; exact .next get (assigned_iff.mp put) (ih.mp next)
    · intro ok
      cases ok with
      | next get put next => exact ⟨get,_,assigned_iff.mpr put,ih.mpr next⟩

def Final (a b : Witness) (le : Bool) (mem : Bytes) (xs : Column) :=
  ∃ t, Round a b le 0 xs (begun mem) t ∧ Written b le 0 xs (begun mem) t ∧
    (∀ i, t a.view.buffer i = mem TypedArrayStates.bufferId i) ∧
    Trace (expect (b.length = some xs.length)) () () () ∧ Indexed b le t xs

def Copy (a b : Witness) (le : Bool) (mem : Bytes) (xs : Column) :=
  a.view.element ≠ b.view.element ∧ Trace (read a le (begun mem) 0 xs) () () () ∧
    (∀ i, begun mem b.view.buffer i = 0) ∧ a.view.buffer ≠ b.view.buffer ∧
    Final a b le mem xs ∧ readBuffer (slots a b) b.id = some outputBuffer ∧
    readBuffer (slots a b) a.id = some sourceBuffer ∧ outputBuffer ≠ sourceBuffer

theorem copy_iff : Copy a b le h xs ↔ Delivery a b le h xs := by
  rw [Copy,read_iff]
  constructor
  · rintro ⟨kind,start,zero,diff,⟨t,run,write,frame,len,observe⟩,buff⟩
    exact ⟨kind,start,zero,diff,⟨t,round_iff.mp run,written_iff.mp write,frame,
      expect_iff.mp len,indexed_iff.mp observe⟩,buff⟩
  · intro ok
    obtain ⟨t,run,write,frame,len,observe⟩ := ok.writes
    exact ⟨ok.kind,ok.initial,ok.clear,ok.distinct,⟨t,round_iff.mpr run,written_iff.mpr write,
      frame,expect_iff.mpr len,indexed_iff.mpr observe⟩,ok.buffers⟩

end JsProof.Test262.TypedSliceCastComposition
