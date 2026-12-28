import Test262TypedRangeFillRead

/-!
Ascending indexed stores after one value conversion. Edits are a
reverse chronological history, matching the typed array store model.
No value conversion hook occurs inside the primitive write loop.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeFill
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

open TypedRange (bounded digit supported machine)
open TypedSetStore (Edits Edit image Applied)
open TypedColumn (lane normalize)
open DataViews (History Admits replay)

def edits (x : Datum) (i : Nat) : Nat → Edits
  | 0 => []
  | n+1 => ⟨i+n,x,x⟩::edits x i n

inductive Written (x : Datum) (i : Nat) : Nat → Edits → Prop where
  | empty : Written x i 0 []
  | more : Written x i n es → Written x i (n+1) (⟨i+n,x,x⟩::es)

variable {k : Family} {e : Element} {x : Datum} {half : Bool} {xs : Column} {i j n : Nat}

theorem written (x : Datum) (i n : Nat) : Written x i n (edits x i n) := by
  induction n with
  | zero => exact .empty
  | succ _ ih => exact .more ih

theorem steps (x : Datum) (i n : Nat) : (edits x i n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [edits,List.length_cons,ih]

theorem placed (within : i+n ≤ xs.length) (hit : j < n) :
    atIndex (image xs (edits x i n)) (i+j) = some x := by
  induction n with
  | zero => cases hit
  | succ n ih =>
    rw [edits]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hit) with
    | inl same =>
      subst j
      exact TypedSetStore.image_here within
    | inr lt =>
      rw [TypedSetStore.image_away (Nat.ne_of_lt (Nat.add_lt_add_left lt i))]
      exact ih (Nat.le_trans (Nat.le_succ _) within) lt

theorem kept (miss : j < i ∨ i+n ≤ j) :
    atIndex (image xs (edits x i n)) j = atIndex xs j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [edits]
    have away : j ≠ i+n := by
      rcases miss with a|a
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le a (Nat.le_add_right _ _))
      · exact Nat.ne_of_gt a
    rw [TypedSetStore.image_away away]
    exact ih (miss.imp_right (Nat.le_trans (Nat.le_succ _)))

theorem stored (single : k ≠ .all) (seen : e ∈ k.elements half)
    (ok : bounded k x 11 = true) : lane e x = some x := by
  obtain ⟨word,nan,enc,dec⟩ := ByteConversions.compare_iff.mp (TypedRange.digit single seen ok)
  refine TypedColumn.lane_iff.mpr (.primitive (d:=x) ?_ enc dec)
  obtain ⟨m,_,rfl⟩ := TypedRange.bounded_value ok
  have big : TypedArrayWrite.isBig e = isBig k := by
    rw [← TypedSetGate.content single seen];cases e <;> rfl
  rw [big,TypedRange.literal]
  cases isBig k <;> rfl

theorem initial (single : k ≠ .all) (seen : e ∈ k.elements half)
    (ok : xs.all (fun d => bounded k d 11) = true) : normalize e xs = some xs := by
  apply TypedColumn.normalize_iff.mpr
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (TypedColumn.lane_iff.mp (stored single seen head)) (ih tail)

theorem run_ready (convert : lane e x = some x) (room : i+n ≤ xs.length) :
    (edits x i n).all (Edit.check xs.length e) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true room,decide_eq_true convert⟩,
        ih (Nat.le_trans (Nat.le_succ _) room)⟩
end JsProof.Test262.TypedRangeFill
