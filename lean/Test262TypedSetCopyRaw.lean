import Test262TypedSetCopyWorld

/-!
The replacement column only projects the result. Reads in the proof
come from byte-level copy of the original source snapshot.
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
def select (ys : Column) (start j : Nat) (v : Datum) : Datum :=
  if j < start then v else (atIndex ys (j-start)).getD v

def applyAt (ys : Column) (start : Nat) : Nat → Column → Column
  | _,[] => []
  | j,x::xs => select ys start j x :: applyAt ys start (j+1) xs

def overlay (xs ys : Column) (start : Nat) := applyAt ys start 0 xs

variable {src dst : Bytes} {le : Bool} {xs ys : Column} {j i n m : Nat}
  {a b : Witness} {v : Datum}

theorem applyAt_length (ys : Column) (i j : Nat) (xs : Column) :
    (applyAt ys i j xs).length = xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons _ _ ih => rw [applyAt,List.length_cons,List.length_cons,ih]

theorem applyAt_hit {k : Nat} (hit : atIndex (applyAt ys i k xs) j = some v) :
    ∃ x, atIndex xs j = some x ∧ select ys i (k+j) x = v := by
  induction xs generalizing j k with
  | nil => cases hit
  | cons _ _ ih =>
    cases j with
    | zero => cases hit;exact ⟨_,rfl,rfl⟩
    | succ j =>
      obtain ⟨x,found,value⟩ := ih (j:=j) (k:=k+1) hit
      rw [Nat.add_assoc,Nat.add_comm 1 j] at value
      exact ⟨x,found,value⟩

theorem overlay_hit (hit : atIndex (overlay xs ys i) j = some v) :
    (∃ k, j = i+k ∧ atIndex ys k = some v) ∨
    ((j < i ∨ i+ys.length ≤ j) ∧ atIndex xs j = some v) := by
  obtain ⟨x,original,value⟩ := applyAt_hit hit
  rw [Nat.zero_add,select] at value
  by_cases low : j < i
  · rw [ite_eq_left low] at value;cases value;exact .inr ⟨.inl low,original⟩
  rw [ite_eq_right low] at value
  have equal : i+(j-i) = j := Nat.add_sub_of_le (Nat.le_of_not_gt low)
  cases read : atIndex ys (j-i) with
  | some z =>
    rw [read] at value;cases value
    exact .inl ⟨_,equal.symm,read⟩
  | none =>
    rw [read] at value;cases value
    have bound : ys.length ≤ j-i := by
      apply Nat.le_of_not_gt
      intro present
      obtain ⟨_,there⟩ := TypedArrayIndex.in_range.mpr present
      rw [read] at there;cases there
    exact .inr ⟨.inr (Nat.le_trans (Nat.add_le_add_left bound i) (Nat.le_of_eq equal)),original⟩

theorem rebuilt (done : Copied a b i ys.length xs.length src dst)
    (initial : Contents b le src xs) (values : Contents a le src ys) :
    Contents b le dst (overlay xs ys i) := by
  intro j x hit
  rcases overlay_hit hit with ⟨k,rfl,got⟩ | ⟨outside,old⟩
  · have fit := TypedArrayIndex.in_range.mp ⟨_,got⟩
    change (TypedArrayResize.format b.view.element).decode
      ((TypedArrays.Transfer.lane b.view le (i+k)).read dst) = _
    rw [done.lane le fit,← done.same]
    exact values k x got
  · change (TypedArrayResize.format b.view.element).decode
      ((TypedArrays.Transfer.lane b.view le j).read dst) = _
    rw [done.stable le outside]
    exact initial j x old

structure EqualKind (a b : Witness) (x : V) (i n m : Nat) (h t : Bytes) : Prop where
  run : Runs (remote a b x) (rawOps (slots a b) (load a b)) ⟨[],h⟩ .start ⟨.result,.normal,⟨[],t⟩⟩
  exact : Copied a b i n m h t

theorem equalKind {x : V} {d : Number} (views : Pair a b n m)
    (same : a.view.element = b.view.element) (fit : i+n ≤ m)
    (ok : TypedArrays.Transfer.scalarOffset x = some d) (step : ArraySearch.truncate d = .natural i)
    (h : Bytes) : EqualKind a b x i n m h (rawCopy a b i h) := by
  obtain ⟨ran,bytes⟩ := TypedArrays.Transfer.raw_run views.source views.target same fit ok step ⟨[],h⟩
  exact ⟨ran,bytes⟩

theorem copies_all (views : Pair a b n n) (same : a.view.element = b.view.element)
    (h : Bytes) :
    EqualKind a b .undef 0 n n h (rawCopy a b 0 h) :=
  equalKind (d:=.nan) views same (Nat.le_of_eq (Nat.zero_add _)) rfl ArraySearch.trunc_special.1 h

theorem byte_identity (views : Pair a b n n) (same : a.view.element = b.view.element)
    (base : a.view.offset = 0) (dest : b.view.offset = 0)
    (blocks : a.view.buffer ≠ b.view.buffer) (h : Bytes) {i : Nat} (hit : i < a.byteLength) :
    rawCopy a b 0 h a.view.buffer i = rawCopy a b 0 h b.view.buffer i := by
  have moved := (copies_all views same h).exact
  have copied := moved.byte hit
  rw [TypedArrays.Transfer.position,dest,base,Nat.zero_mul,Nat.zero_add] at copied
  exact (moved.separate blocks i).trans copied.symm
end JsProof.Test262.TypedSetCopy
