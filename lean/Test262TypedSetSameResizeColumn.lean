import Test262ForOfResizeCopy
import Test262TypedSetCopyWorld
import Test262TypedSpan

/-!
Whole-element transfer through a successful or refused unshared
ArrayBuffer resize. Capacity can change repeatedly. A later growth
retains only the current prefix, and exposes zeros past that prefix.
The byte-level relation allows either endianness and all element types.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Filled exactCell)
open ByteConversions (Column atIndex)
open DataViews (Bytes zeros)
open TypedSetCopy (Pair Contents slots load)
open TypedArrays.Transfer (Runs Copied remote rawOps rawCopy)
open Resizable (Block Resize)
open ForOf.Resize (scalar)
open TypedArrayResize (format)
open TypedSpan (Indexed)

def view (e : Element) : View := ⟨e,0,0,none⟩
def record (id : ObjectId) (e : Element) (b : Block) : Witness :=
  ⟨id,view e,.live b.size⟩

def fit (pad : Datum) : Column → Nat → Column
  | _,0 => []
  | [],n+1 => pad :: fit pad [] n
  | x::xs,n+1 => x :: fit pad xs n

def resized (e : Element) (xs : Column) (n : Nat) (success : Bool) :=
  if success then fit (scalar e 0) xs n else xs

theorem fit_length (pad : Datum) (xs : Column) (n : Nat) :
    (fit pad xs n).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> rw [fit,List.length_cons,ih]

variable {i n m : Nat} {xs : Column} {pad v : Datum} {e : Element}
  {le : Bool} {b c : Block}

theorem cell (seen : atIndex (fit pad xs n) i = some v) :
    i < n ∧ (atIndex xs i = some v ∨ (xs.length ≤ i ∧ v = pad)) := by
  induction n generalizing xs i with
  | zero => cases seen
  | succ n ih =>
    cases xs with
    | nil =>
      refine ⟨?_,.inr ⟨Nat.zero_le _,?_⟩⟩
      · have lt := TypedArrayIndex.in_range.mp ⟨_,seen⟩
        rwa [fit_length] at lt
      · cases i with
        | zero => cases seen;rfl
        | succ i =>
          rcases (ih (xs:=[]) (i:=i) seen).2 with bad|ok
          · cases bad
          · exact ok.2
    | cons x xs =>
      cases i with
      | zero => cases seen;exact ⟨Nat.zero_lt_succ _,.inl rfl⟩
      | succ i =>
        obtain ⟨lt,hit⟩ := ih (xs:=xs) (i:=i) seen
        refine ⟨Nat.succ_lt_succ lt,?_⟩
        exact hit.imp id fun p => ⟨Nat.succ_le_succ p.1,p.2⟩

structure Image (e : Element) (le : Bool) (m : Nat) (b : Block) (xs : Column) : Prop where
  size : b.size = xs.length*e.bytes
  limit : b.maximum = m*e.bytes
  values : ∀ i v, atIndex xs i = some v → ForOf.Resize.load e le i b = .primitive v

theorem Image.count (ok : Image e le m b xs) (id : ObjectId) :
    (record id e b).length = some xs.length := by
  rw [record,TypedArrays.tracking_length rfl (Nat.zero_le _)]
  change some ((b.size-0)/e.bytes) = _
  rw [ok.size,Nat.sub_zero,Nat.mul_div_cancel _ e.positive]

theorem Image.contents (ok : Image e le m b xs) (id : ObjectId) :
    Contents (record id e b) le b.data xs := by
  intro j x hit
  have seen := ok.values j x hit
  unfold ForOf.Resize.load DataViews.Span.read at seen
  unfold Snapshot.value Snapshot.span DataViews.Span.read
  dsimp only [record,view]
  rw [Nat.zero_add]
  exact seen

theorem Image.changed (ok : Image e le m b xs)
    (step : Resize 0 b (n*e.bytes) true (true,c)) :
    Image e le m c (fit (scalar e 0) xs n) := by
  refine ⟨by rw [fit_length,step.copied.2.2.1],step.copied.2.2.2.1.trans ok.limit,?_⟩
  intro j x hit
  obtain ⟨lt,old⟩ := cell hit
  have post := Nat.mul_le_mul_right e.bytes (show j+1 ≤ n from lt)
  rcases old with old|⟨later,rfl⟩
  · have inside : (j+1)*e.bytes ≤ b.size := by
      rw [ok.size]
      exact Nat.mul_le_mul_right _ (TypedArrayIndex.in_range.mp ⟨_,old⟩)
    exact (ForOf.Resize.sameBytes inside post step).trans (ok.values _ _ old)
  · apply ForOf.Resize.grownBytes _ post step
    rw [ok.size]
    exact Nat.mul_le_mul_right _ later

theorem Image.attempt (ok : Image e le m b xs) (inside : n ≤ m) (success : Bool) :
    ∃ c, Resize 0 b (n*e.bytes) success (success,c) ∧
      Image e le m c (resized e xs n success) := by
  have allowed : n*e.bytes ≤ b.maximum := by
    rw [ok.limit]
    exact Nat.mul_le_mul_right _ inside
  cases success
  · exact ⟨_,.unavailable allowed,ok⟩
  · exact ⟨_,.transferred allowed,ok.changed (.transferred allowed)⟩
end JsProof.Test262.TypedSetSameResize
