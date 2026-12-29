import Test262TypedWithLoop
import ObjectTypedRegionLaws
import ObjectResizableBuffer

/-!
A length-tracking whole-buffer view. Sizes in the interface count elements.
The underlying constructor, IsValidIntegerIndex and resize operate in bytes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTracking
open Values Objects
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open TypedArrayStates (Layout targetId bufferId target)
open TypedArrayResize (format codec)
open DataViews (Bytes History Encoding Update Admits replay zeros pack pack_zero pack_congr)
open Resizable (Block Resize resized)
open TypedWith (Image)

def layout (e : Element) : Layout := ⟨e,0,none⟩

def init (e : Element) : TypedArrays.Region.Input Nat :=
  ⟨e,bufferId,false,fun n => (.ok 0,n),none,fun n => .live (n*e.bytes)⟩

def witness (e : Element) (n : Nat) := (layout e).record (.live (n*e.bytes))
def snap (e : Element) (n : Nat) (le : Bool) (h : Bytes) : Snapshot :=
  ⟨witness e n,le,h⟩

theorem created (e : Element) (n : Nat) :
    TypedArrays.Region.Constructed (init e) targetId n (.ok (witness e n),n) :=
  .aligned (start:=0) (t:=n) rfl (Nat.zero_mod _) (.omitted rfl
    (.success (size:=n*e.bytes) rfl (.auto rfl (Nat.zero_le _))))

theorem fits (e : Element) (n : Nat) : (layout e).view.Fits (n*e.bytes) :=
  (TypedArrays.tracking_iff rfl).mpr (Nat.zero_le _)

theorem validated (e : Element) (n : Nat) :
    let h := (layout e).store (.live (n*e.bytes))
    TypedArrays.validate h.slots h.load target = .normal (witness e n) :=
  TypedArrayStates.live (fits e n)

theorem sized (e : Element) (n : Nat) : (witness e n).length = some n := by
  rw [witness,Layout.record,TypedArrays.live_length (fits e n)]
  change some ((n*e.bytes - 0)/e.bytes) = some n
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive]

def block (e : Element) (n m : Nat) (h : Bytes) : Block := ⟨n*e.bytes,m*e.bytes,h⟩
def zero (e : Element) : Datum := TypedSpeciesDestination.zero e

variable {e : Element} {n m r i : Nat} {h : Bytes} {b : Block} {le : Bool}

theorem extend (room : r ≤ m) (e : Element) (n : Nat) (h : Bytes) :
    Resize bufferId (block e n m h) (r*e.bytes) true
      (true,resized bufferId (block e n m h) (r*e.bytes)) :=
  .transferred (Nat.mul_le_mul_right _ room)

theorem bytestream (e : Element) (n : Nat) (le : Bool) (h : Bytes) (i : Nat) :
    (snap e n le h).value i = (format e).decode (pack (h bufferId) le (i*e.bytes) e.bytes) := by
  change (format e).decode (pack (h bufferId) le (0+i*e.bytes) e.bytes) = _
  rw [Nat.zero_add]

theorem blank (e : Element) (n : Nat) (le : Bool) (i : Nat) :
    (snap e n le zeros).value i = .primitive (zero e) := by
  rw [bytestream,pack_zero (bytes:=zeros) (fun _ => rfl),(codec _).2.1]
  exact (TypedSpeciesDestination.zero_value e).2

theorem prefix_cell (step : Resize bufferId (block e n m h) (r*e.bytes) true (true,b))
    (pre : i < n) (post : i < r) :
    (snap e r le b.data).value i = (snap e n le h).value i := by
  rw [bytestream,bytestream]
  apply congrArg (format e).decode
  apply pack_congr
  intro j inside
  apply step.copied.2.2.2.2.1
  have span : i*e.bytes+j < (i+1)*e.bytes := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left inside _
  exact Nat.lt_of_lt_of_le span (Nat.le_min.mpr
    ⟨Nat.mul_le_mul_right _ pre,Nat.mul_le_mul_right _ post⟩)

theorem new_cell (step : Resize bufferId (block e n m h) (r*e.bytes) true (true,b))
    (high : n ≤ i) (post : i < r) :
    (snap e r le b.data).value i = .primitive (zero e) := by
  rw [← blank e r le i,bytestream,bytestream]
  apply congrArg (format e).decode
  apply pack_congr
  intro j inside
  have span : i*e.bytes+j < (i+1)*e.bytes := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left inside _
  exact step.copied.2.2.2.2.2 _
    (Nat.le_trans (Nat.mul_le_mul_right _ high) (Nat.le_add_right _ _))
    (Nat.lt_of_lt_of_le span (Nat.mul_le_mul_right _ post))
end JsProof.Test262.TypedTracking
