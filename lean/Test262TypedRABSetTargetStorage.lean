import Test262TypedRABSetTargetRead
import Test262TypedRABSetSourceDense

/-!
The write index in the selected view and the absolute packet index
name the very same byte span. Transport the complete writes, retaining
the untouched prefix and suffix read by the independent full view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled region)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABSetSource (entries entry replace replace_length toIndex offset numeric)

open TypedRABSetSource (width)
open TypedRABOrigin (Compared)

def full : Region := ⟨0,none⟩

variable {e : Element} {le : Bool} {b : Block} {r : Region}
  {i : Nat} {ys : Column} {h t : Bytes} {xs zs : Packet}

theorem absolute (r : Region) (e : Element) (le : Bool) (b : Block) (i : Nat) :
    region (r.record e b) le i = region (full.record e b) le (r.offset+i) := by
  change DataViews.Span.mk 0 (r.offset*e.bytes+i*e.bytes) e.bytes le =
    DataViews.Span.mk 0 (0*e.bytes+(r.offset+i)*e.bytes) e.bytes le
  rw [Nat.zero_mul,Nat.zero_add,Nat.add_mul]

theorem shifted (writes : Filled (r.record e b) le i ys h t) :
    Filled (full.record e b) le (r.offset+i) ys h t := by
  induction writes with
  | nil => exact .nil
  | cons code decoded change _ ih =>
    rw [absolute] at change
    exact .cons code decoded change ih

theorem lane (e : Element) (le : Bool) (b : Block) (i : Nat) :
    readAt (full.record e b) le i b.data = ForOf.Resize.load e le i b := by
  change (format e).decode (DataViews.pack (b.data 0) le (0*e.bytes+i*e.bytes) e.bytes) =
    (format e).decode (DataViews.pack (b.data 0) le (i*e.bytes) e.bytes)
  rw [Nat.zero_mul,Nat.zero_add]

theorem initial (image : Image e le (unpackCells xs) b) :
    Contents (full.record e b) le b.data (entries e xs) := by
  apply TypedRABSetSource.contents
  intro k live
  rw [lane]
  exact image.atIndex _ live

theorem observed (image : Image e le (unpackCells xs) b) (same : xs = zs) :
    Compared (full.record e b) le b.data xs.length (cell xs) zs := by
  have live : (full.record e b).length = some xs.length := by
    rw [IteratorResize.measured image,Region.length,ite_eq_left (show full.endPos ≤ (unpackCells xs).size from Nat.zero_le _)]
    rfl
  exact TypedRABOrigin.compared live (Nat.le_trans image.bound (by decide))
    (fun i hit => (lane e le b i).trans (image.atIndex i hit))
    ((TypedRABSetSource.rebuild _ rfl).trans same)

theorem updated (image : Image e le (unpackCells xs) b)
    (writes : Filled (r.record e b) le i (entries e zs) b.data t) :
    Image e le (unpackCells (replace xs zs (r.offset+i))) {b with data:=t} := by
  have after : Contents (full.record e b) le t (entries e (replace xs zs (r.offset+i))) := by
    rw [TypedRABSetSource.overlay]
    have moved := shifted writes
    have old := initial image
    intro j v hit
    rcases TypedSetCopy.overlay_hit hit with ⟨k,rfl,found⟩ | ⟨away,found⟩
    · exact moved.read found
    cases away with
    | inl low => exact (TypedSetTables.stored_before moved low).trans (old _ _ found)
    | inr high => exact (TypedSetTables.stored_after moved high).trans (old _ _ found)
  refine ⟨?_,?_,image.max,?_⟩
  · change (replace _ _ _).length ≤ 8
    rw [replace_length]
    exact image.bound
  · change b.size = (replace _ _ _).length*e.bytes
    rw [replace_length]
    exact image.size
  intro j live
  rw [← lane]
  exact TypedRABSetSource.read_row after live
end JsProof.Test262.TypedRABSetTarget
