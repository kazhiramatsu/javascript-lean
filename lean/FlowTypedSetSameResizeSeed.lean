import Test262TypedSetSameResize
import FlowTypedSetCopyRead
import FlowTypedCallbackWriteIndexed

/-! Initialize the auto-length source with real indexed setter calls.
Intermediate stores are shared across all choices of the ambient heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResizeComposition
open TypedSetSameResize
open Objects.TypedArrays (Witness Element)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Flow.Linear (Code require)
open DataViewFlow (Trace)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (required followed)
open Values (Datum)
variable {p : TypedSetSameResize.Program} {w : Witness} {i n m : Nat} {e : Element}
  {b c : Block} {h t : Bytes} {x : Datum} {xs : Column} {le success diagnostic : Bool}
open TypedWriteComposition (indexed indexed_iff)
open TypedArrayWrite (fromView fromHeap)
open Objects.Assign (indexKey)
open TypedSetCopyComposition (read contents_iff)

def Assigned (w : Witness) (le : Bool) (i : Nat) (x : Datum) (h t : Bytes) :=
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (heap : Objects.Heap S),
    Trace (indexed hook (fromView ⟨w,le,h⟩) (indexKey i) (.primitive x))
      (fromHeap ⟨w,le,h⟩ heap) (.normal true) (fromHeap ⟨w,le,t⟩ heap)

theorem assigned_iff : Assigned w le i x h t ↔ OwnWrite w le i x h t :=
  ⟨fun trace S hook call heap => indexed_iff.mp (trace S hook heap) call,
    fun ok S hook heap => indexed_iff.mpr fun call => ok S hook call heap⟩

def Filled (w : Witness) (le : Bool) : Nat → Column → Bytes → Bytes → Prop
  | _,[],h,t => h = t
  | i,x::more,h,t => ∃ u, Assigned w le i x h u ∧ Filled w le (i+1) more u t

theorem filled_iff : Filled w le i xs h t ↔ TypedSetSameResize.Assignments w le i xs h t := by
  induction xs generalizing i h with
  | nil =>
    rw [Filled]; constructor
    · rintro rfl; exact .nil
    · intro ok; cases ok; rfl
  | cons x xs ih =>
    rw [Filled]
    constructor
    · rintro ⟨_,step,rest⟩; exact .cons (assigned_iff.mp step) (ih.mp rest)
    · intro ok; cases ok with
      | cons step rest => exact ⟨_,assigned_iff.mpr step,ih.mpr rest⟩

def picture (e : Element) (le : Bool) (m : Nat) (b : Block) (xs : Column) : Code Unit Unit :=
  require (b.size = xs.length*e.bytes) <| require (b.maximum = m*e.bytes) <|
    read (record 1 e b) le b.data 0 xs

theorem picture_iff : Trace (picture e le m b xs) () () () ↔ Image e le m b xs := by
  rw [picture,required,required,contents_iff]
  constructor
  · rintro ⟨size,limit,all⟩
    refine ⟨size,limit,?_⟩
    intro j x hit
    have seen := all j x hit
    unfold Snapshot.value Snapshot.span Objects.DataViews.Span.read at seen
    dsimp only [record,view] at seen
    rw [Nat.zero_add] at seen
    exact seen
  · intro ok; exact ⟨ok.size,ok.limit,ok.contents _⟩

def Prepared (e : Element) (le : Bool) (m : Nat) (xs : Column) (h : Bytes) :=
  Filled (record 1 e (block e xs.length m zeros)) le 0 xs zeros h ∧
  Trace (picture e le m (block e xs.length m h) xs) () () ()

theorem prepared_iff : Prepared e le m xs h ↔ Seed e le m xs h := by
  rw [Prepared,filled_iff,picture_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun ok => ⟨ok.written,ok.image⟩⟩

end JsProof.Test262.TypedSetSameResizeComposition
