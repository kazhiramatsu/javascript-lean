import ObjectTypedTransferCall
import Test262TypedSetStoreReceiver

/-!
A pair of typed-array views backed by one or two physical blocks.
Both may be ordinary or shared. The receiver uses the exact layout
selected by its constructor. A prefix source shares its capacity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
def fresh (n : Nat) (e : Element) (f : Factory) : Witness :=
  let a := record n e f
  ⟨typedSrc,{a.view with buffer:=secondary},a.capacity⟩

def prefixView (b : Witness) (n : Nat) : Witness :=
  ⟨typedSrc,{b.view with fixed:=some n},b.capacity⟩

def slots (a b : Witness) : Slots := fun i =>
  if i = b.id then some b.view else if i = a.id then some a.view else none

def load (a b : Witness) : Observe := fun j =>
  if j = b.view.buffer then b.capacity
  else if j = a.view.buffer then a.capacity
  else .detached

structure Pair (a b : Witness) (n m : Nat) : Prop where
  distinct : a.id ≠ b.id
  source : Present (slots a b) (load a b) a n
  target : Present (slots a b) (load a b) b m

variable {a b : Witness} {n m i : Nat} {k e : Element} {f g : Factory}

theorem pair (diff : a.id ≠ b.id) (buffers : a.view.buffer = b.view.buffer → b.capacity = a.capacity)
    (src : a.length = some n) (dst : b.length = some m) : Pair a b n m := by
  refine ⟨diff,⟨?_,?_,src⟩,⟨ite_eq_left rfl,ite_eq_left rfl,dst⟩⟩
  · rw [slots,ite_eq_right diff,ite_eq_left rfl]
  · rw [load]
    by_cases same : a.view.buffer = b.view.buffer
    · rw [ite_eq_left same];exact buffers same
    rw [ite_eq_right same,ite_eq_left rfl]

theorem apart (small : n ≤ 4096) (size : m ≤ 4096) :
    Pair (fresh n k g) (record m e f) n m :=
  pair (a:=fresh n k g) (b:=record m e f) (show typedSrc ≠ targetId by decide) (fun impossible => False.elim ((show secondary ≠ bufferId by decide) impossible))
    (TypedStaticStore.length small k g) (TypedStaticStore.length size e f)

theorem shared (range : n ≤ m) (size : m ≤ 4096) :
    Pair (prefixView (record m e f) n) (record m e f) n m := by
  refine pair (a:=prefixView (record m e f) n) (b:=record m e f)
    (show typedSrc ≠ targetId by decide) (fun _ => rfl) ?_ (TypedStaticStore.length size e f)
  let v := {(record m e f).view with fixed:=some n}
  have fits : v.Fits (m*e.bytes) := by
    apply (TypedArrays.fixed_iff (count:=n) rfl).mpr
    change 0+n*e.bytes ≤ _
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_right _ range
  exact TypedArrays.live_length (i:=typedSrc) fits

def merge (src dst : Bytes) : Bytes := fun block j =>
  if block = secondary then src bufferId j else dst block j

def Contents (a : Witness) (le : Bool) (mem : Bytes) (xs : Column) :=
  ∀ i v, atIndex xs i = some v → (Snapshot.mk a le mem).value i = .primitive v

variable {src dst : Bytes} {le : Bool} {xs : Column}

theorem merge_source (read : Contents (record n e f) le src xs) :
    Contents (fresh n e f) le (merge src dst) xs := by
  intro j v hit
  exact read j v hit

theorem merge_target (read : Contents (record n e f) le dst xs) :
    Contents (record n e f) le (merge src dst) xs := by
  intro j v hit
  exact read j v hit

theorem first_cells (read : Contents b le dst xs) (n : Nat) :
    Contents (prefixView b n) le dst (xs.take n) := by
  have keep : ∀ (ys : Column) j y n, atIndex (ys.take n) j = some y → atIndex ys j = some y := by
    intro ys j y n
    induction ys generalizing j n with
    | nil => cases n <;> intro h <;> cases h
    | cons _ _ ih =>
      cases n with
      | zero => intro h;cases h
      | succ n => cases j with
        | zero => exact id
        | succ j => exact ih j n
  intro i v hit
  exact read i v (keep _ _ _ _ hit)
end JsProof.Test262.TypedSetCopy
