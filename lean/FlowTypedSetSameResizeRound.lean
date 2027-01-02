import FlowTypedSetSameResizeSeed
import FlowTypedResizeBlock
import FlowTypedStorageIndexed
import FlowTypedSetStoreHistory

/-! Every prefix of the initialization is executable on an arbitrary
ambient heap. The copy reads its source before modifying the same
buffer. Its bytewise stability is retained for the next resize. -/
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
open TypedWriteComposition (indexed)
open TypedArrayWrite (fromView fromHeap)
open Objects.Assign (indexKey)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedResizeComposition (adjust adjust_iff)
open TypedSetCopyComposition (Bits bits_iff)

def putAll {S : Type} (hook : TypedArrayWrite.Primitive S) (w : Witness) (le : Bool) :
    Nat → Column → Code (TypedArrayWrite.State S) Unit
  | _,[] => .done ()
  | i,x::more =>
    (assertResult (indexed hook (fromView ⟨w,le,zeros⟩) (indexKey i) (.primitive x)) (.normal true)).bind
      fun _ => putAll hook w le (i+1) more

theorem put_all {S : Type} (hook : TypedArrayWrite.Primitive S) (heap : Objects.Heap S)
    (ok : Filled w le i xs h t) :
    Trace (putAll hook w le i xs) (fromHeap ⟨w,le,h⟩ heap) () (fromHeap ⟨w,le,t⟩ heap) := by
  induction xs generalizing h i with
  | nil =>
    rw [Filled] at ok
    cases ok
    exact .refl
  | cons x xs ih =>
    obtain ⟨u,first,rest⟩ := ok
    rw [putAll,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    exact ⟨(),_,Flow.VM.execution_iff.mp (assert_iff.mpr (first S hook heap)),
      Flow.VM.execution_iff.mp (ih rest)⟩

def CheckedView (e : Element) (le : Bool) (b : Block) (xs : Column) :=
  Trace (expect ((target e b).length = some xs.length)) () () () ∧
  TypedStorage.Indexed (target e b) le b.data xs

theorem checked_view : CheckedView e le b xs ↔ Matches e le b xs := by
  rw [CheckedView,expect_iff,TypedStorage.indexed_iff,Matches]

def Returned (e : Element) (le : Bool) (m : Nat) (b : Block) (xs : Column) :=
  TypedSetCopy.Pair (source e b) (target e b) xs.length xs.length ∧
  Bits (source e b) (target e b) .undef 0 xs.length xs.length b.data (result e b).data ∧
  (∀ block byte, (result e b).data block byte = b.data block byte) ∧
  Trace (picture e le m (result e b) xs) () () () ∧ CheckedView e le (result e b) xs

theorem returned_iff : Returned e le m b xs ↔ CopiedBack e le m b xs := by
  rw [Returned,bits_iff,picture_iff,checked_view,Matches]
  constructor
  · rintro ⟨a,run,same,img,len,read⟩
    exact ⟨a,run.run,run.exact,same,img,len,read⟩
  · intro ok
    exact ⟨ok.receivers,⟨ok.normal,ok.copy⟩,ok.stable,ok.next,ok.length,ok.read⟩

def Repeated (e : Element) (le : Bool) (m : Nat) (b : Block) (xs : Column)
    (n : Nat) (success : Bool) (c : Block) :=
  Trace (adjust 0 (n*e.bytes) success) b success c ∧ Returned e le m c (resized e xs n success)

theorem repeated_iff : Repeated e le m b xs n success c ↔ Round e le m b xs n success c := by
  rw [Repeated,adjust_iff,returned_iff]
  exact ⟨fun ⟨step,replay⟩ => ⟨step,replay⟩,fun ok => ⟨ok.resizedBlock,ok.transfer⟩⟩

end JsProof.Test262.TypedSetSameResizeComposition
