import Test262TypedSetCopyPayload

/-!
ECMA-262 2025 §23.2.3.26.1 step 24. Each iteration decodes
the source lane and re-encodes the numeric datum for the target.
Aliased storage is read through the pre-loop snapshot. Otherwise
the current source block is read on every iteration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTables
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
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
def active (a b : Witness) (original current : Bytes) : Bytes :=
  if a.view.buffer = b.view.buffer then original else current

def writeOne (b : Witness) (le : Bool) (i : Nat) (x : Datum) (h : Bytes) : Option Bytes := do
  let (word,_) ← (format b.view.element).encode (converted b.view.element x)
  return (region b le i).write word h

def recode (a b : Witness) (le : Bool) (h : Bytes) :
    Nat → Nat → Nat → Bytes → Option Bytes
  | _,_,0,t => some t
  | i,j,n+1,t => do
    let .primitive x := (Snapshot.mk a le (active a b h t)).value i | none
    let u ← writeOne b le j x t
    recode a b le h (i+1) (j+1) n u

def ops (a b : Witness) (le : Bool) : Ops Bytes :=
  {rawOps (TypedSetCopy.slots a b) (TypedSetCopy.load a b) with
    copy := fun h dst i src n => do
      guard (dst = b.id ∧ src = a.id ∧ a.view.element ≠ b.view.element)
      let t ← recode a b le h.extra 0 i n h.extra
      return (.normal (),{h with extra:=t})}

variable {a b : Witness} {le : Bool} {h t u : Bytes} {xs ys : Column} {i j k w : Nat}

def Pending (a b : Witness) (le : Bool) (h t : Bytes) (i : Nat) (xs : Column) :=
  ∀ k d, atIndex xs k = some d →
    (Snapshot.mk a le (active a b h t)).value (i+k) = .primitive d

theorem active_head (a b : Witness) (h : Bytes) : active a b h h = h := by
  unfold active
  split <;> rfl

theorem active_read (write : DataViews.Stores (region b le j) w t u) (i : Nat) :
    (Snapshot.mk a le (active a b h u)).value i =
    (Snapshot.mk a le (active a b h t)).value i := by
  by_cases same : a.view.buffer = b.view.buffer
  · rw [active,active,ite_eq_left same,ite_eq_left same]
  rw [active,active,ite_eq_right same,ite_eq_right same]
  unfold Snapshot.value
  apply congrArg
  apply DataViews.pack_congr
  intro n _
  exact write.outside _ _ (.inl same)

theorem recoded (exactValues : xs.all (exactCell b.view.element) = true)
    (read : Pending a b le h t i xs) (j : Nat) :
    ∃ u, recode a b le h i j xs.length t = some u ∧ Filled b le j xs t u := by
  induction xs generalizing t i j with
  | nil => exact ⟨_,rfl,.nil⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at exactValues
    obtain ⟨n,flag,encoded,decoded⟩ := ByteConversions.compare_iff.mp exactValues.1
    let span := region b le j
    have write := span.stores n t
    have later : Pending a b le h (span.write n t) (i+1) xs := by
      intro k d found
      rw [active_read write,Nat.add_assoc,Nat.add_comm 1 k]
      exact read (k+1) d found
    obtain ⟨final,computed,filled⟩ := ih exactValues.2 later (j+1)
    refine ⟨final,?_,.cons encoded decoded write filled⟩
    have head : (Snapshot.mk a le (active a b h t)).value i = .primitive x := read 0 _ rfl
    rw [List.length_cons,recode,head]
    change (writeOne b le j x t).bind _ = _
    rw [writeOne,encoded]
    exact computed

theorem stored_after (write : Filled b le i xs h t) (high : i+xs.length ≤ j) :
    (Snapshot.mk b le t).value j = (Snapshot.mk b le h).value j := by
  induction write with
  | nil => rfl
  | @cons x _ _ i _ _ more _ _ _ wrote _ ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at high
    rw [ih high]
    unfold Snapshot.value
    apply congrArg
    apply DataViews.pack_congr
    intro k _
    have after : (region b le i).start+(region b le i).width ≤ (region b le j).start := by
      rw [successive]
      have below : i+1 ≤ j := Nat.le_trans (Nat.le_add_right _ _) high
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ below) _
    exact wrote.outside _ _ (.inr (.inr (Nat.le_trans after (Nat.le_add_right _ _))))

theorem stored_before (write : Filled b le i xs h t) (low : j < i) :
    (Snapshot.mk b le t).value j = (Snapshot.mk b le h).value j := by
  unfold Snapshot.value
  apply congrArg
  apply DataViews.pack_congr
  intro k inside
  apply write.earlier
  have before : (region b le (j+1)).start ≤ (region b le i).start :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _
  rw [← successive] at before
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) before

theorem untouched (write : Filled b le i xs h t)
    {id : ObjectId} (diff : id ≠ b.view.buffer) (k : Nat) : t id k = h id k := by
  induction write with
  | nil => rfl
  | cons _ _ stored _ ih => exact ih.trans (stored.outside _ _ (.inl diff))
end JsProof.Test262.TypedSetTables
