import Test262TypedRangeDetachRead

/-!
The original 4096-cell convenience check is sufficient for small
rows. Here a separate bound and the factory's general size theorem
cover 10000 cells without allocating them in the verifier.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetach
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
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

open TypedArrays (fixed_iff tracking_iff live_length)
open TypedArrayFamily (address)
open TypedArrayBrands (Node)
open TypedArrayInstances (PrototypeRead prototype_read)
open Arrays.DenseFill (state empty Prefix)
open Assign (indexKey)

def layout (n : Nat) (e : Element) (f : Factory) :=
  (TypedArraySetup.Request.via n).layout e f

def room (n : Nat) (e : Element) := n*e.bytes

def active (n : Nat) (e : Element) (f : Factory) :=
  (layout n e f).record (.live (room n e))

structure Prepared (n : Nat) (e : Element) (f : Factory) : Prop where
  limit : room n e * 2 ≤ 1048576
  allocated : perform (plan (room n e) f) ⟨0,0⟩ = some ⟨room n e,maximum (room n e) f⟩
  constructible : (Node.concrete e).constructible = true
  prototype : PrototypeRead e (address .prototype e)
  live : let pre := (layout n e f).store (.live (room n e))
         validate pre.slots pre.load target = .normal (active n e f)
  length : (active n e f).length = some n
  detach : Detached (layout n e f) (room n e)

variable {n v i : Nat} {e : Element} {f : Factory} {flags : Features} {half : Bool}

theorem ready (small : n ≤ 65536) (selected : f ∈ factories .mutable flags) : Prepared n e f := by
  have fits : (layout n e f).view.Fits (room n e) := by
    cases auto : tracks f
    · apply (fixed_iff (count := n) ?_).mpr
      · exact Nat.le_of_eq (Nat.zero_add _)
      · change (if tracks f then none else some n) = _
        rw [auto];rfl
    · apply (tracking_iff ?_).mpr
      · exact Nat.zero_le _
      · change (if tracks f then none else some n) = _
        rw [auto];rfl
  have width : e.bytes ≤ 8 := by cases e <;> decide
  refine ⟨Nat.mul_le_mul_right 2 (Nat.mul_le_mul small width),
    TypedArraySetup.sized _ _ (selected_mutable selected).1,rfl,prototype_read _,
    TypedArrayStates.live fits,?_,TypedArraySetup.detach _ _⟩
  rw [active,TypedArrayStates.Layout.record,live_length fits]
  change some ((if tracks f then none else some n).getD ((n*e.bytes-0)/e.bytes)) = _
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive]
  cases tracks f <;> rfl

def DenseInput (n v : Nat) :=
  Arrays.resize (empty (some 1)) 0 n = (true,state (some 1) n (num v) 0) ∧
  (∀ k, k < n → Arrays.writeElement (state (some 1) n (num v) k) n true (indexKey k)
    (num v) = (true,state (some 1) n (num v) (k+1))) ∧
  Prefix (some 1) n (num v) n

def accepted : Initialization → Bool
  | .count => true
  | .dense v => decide (v ≤ 10)

def Initialization.cell : Initialization → Datum
  | .count => .number (.ofNat 0)
  | .dense v => .number (.ofNat v)

theorem dense (small : n ≤ 65536) (v : Nat) : DenseInput n v := by
  have fits : n ≤ Arrays.maxLength := Nat.le_trans small (by decide)
  exact ⟨Arrays.DenseFill.resized _ _ _,fun _ hit => Arrays.DenseFill.each _ _ fits hit,
    Arrays.DenseFill.complete _ _ fits⟩

theorem exact {s : Initialization} (ok : accepted s = true) (seen : e ∈ Family.numeric.elements half) :
    exactCell e s.cell = true := by
  have cell : ∃ j, j < 11 ∧ s.cell = ForOf.Resize.scalar e j := by
    have kind : (format e).big = false := by
      rw [← show isBig .numeric = false from rfl,← TypedSetGate.content (by decide) seen]
      cases e <;> rfl
    cases s with
    | count => exact ⟨0,by decide,by unfold ForOf.Resize.scalar;rw [kind];rfl⟩
    | dense v => exact ⟨v,of_decide_eq_true ok,by unfold ForOf.Resize.scalar;rw [kind];rfl⟩
  obtain ⟨j,lt,same⟩ := cell
  have hit := ByteConversions.compare_iff.mpr (IteratorResize.small e lt)
  have cast : ForOf.Resize.conversion e j =
      TypedArrayIndex.converted e (ForOf.Resize.scalar e j) := by cases e <;> rfl
  rw [same]
  rw [cast] at hit
  exact hit

theorem repeat_exact {d : Datum} (ok : exactCell e d = true) (n : Nat) :
    (List.replicate n d).all (exactCell e) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.all_cons,ok,ih];rfl

theorem initialized {s : Initialization} (ok : accepted s = true)
    (seen : e ∈ Family.numeric.elements half) (n : Nat) (f : Factory) (le : Bool) :
    ∃ h, TypedArrayIndex.Filled (active n e f) le 0 (List.replicate n s.cell) DataViews.zeros h :=
  TypedArrayIndex.fill (repeat_exact (exact ok seen) n) le 0 _
end JsProof.Test262.TypedRangeDetach
