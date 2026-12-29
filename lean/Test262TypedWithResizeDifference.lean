import Test262TypedWithResize

/-!
A RangeError witness names both lengths. Compute the relative position
with the original length and check it after the single coercion. This
lemma is separate from any engine observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

open TypedArrays.Relative (within actual within_iff)
open TypedArrays.Replacement (Revalidated)
open ArraySearch (truncate)

variable {p : Program} {q : Plan}

theorem Selected.reject (ready : Selected .resize p q) (claim : p.result = .rangeError) :
    q = .range := by
  have possible : ∃ e, e ∈ kinds .resize p.family true := by
    cases t : p.family with
    | numeric | all => exact ⟨.float64,.head _⟩
    | big => exact ⟨.bigInt64,.head _⟩
  obtain ⟨e,member⟩ := possible
  have step := (Bool.and_eq_true_iff.mp (ready.each e member)).2
  cases q with
  | range => rfl
  | copy n i v =>
    unfold outcome at step
    rw [claim] at step
    obtain ⟨_,bad⟩ := Bool.and_eq_true_iff.mp step
    have no := (of_decide_eq_true bad).2.1
    cases no

def Cause (p : Program) :=
  Checked (machine p) start (index p) (value p) (.normal .range,resized p start) ∧
  ∃ x middle y,
    (machine p).check start = some p.shape.count ∧
    (machine p).number start (index p) = some (.normal x,middle) ∧
    (machine p).scalar middle (value p) = some (.normal y,resized p start) ∧
    (machine p).check (resized p start) = some p.shape.next ∧
    within p.shape.count (truncate x) p.shape.next = none

theorem Passed.range_cause (done : Passed .resize p) (claim : p.result = .rangeError) :
    Cause p := by
  obtain ⟨q,ready,_⟩ := done.calls
  have eq := ready.reject claim
  subst q
  refine ⟨ready.conversion,?_⟩
  cases ready.conversion with
  | valid captured run =>
    cases Option.some.inj (captured.symm.trans ready.before)
    cases run with
    | normal index step =>
      cases step with
      | normal coercion final =>
        obtain ⟨_,why,result⟩ := final
        cases result
        cases why with
        | rejected miss =>
          rw [ready.after] at miss
          exact ⟨_,_,_,ready.before,index,coercion,ready.after,miss⟩

theorem Pass.range_cause {strict : Bool} {text : String} (done : Pass .resize strict text) :
    ∃ ts p, LexedWith lexAll strict text ts ∧ parse .resize ts = some p ∧
      Passed .resize p ∧ (p.result = .rangeError → Cause p) := by
  obtain ⟨ts,p,bound,read,ok⟩ := done
  exact ⟨ts,p,bound,read,ok,ok.range_cause⟩

theorem Cause.numeric (cause : Cause p) {n : Number}
    (simple : p.inIndex = false) (eq : p.index = .number n) :
    within p.shape.count (truncate n) p.shape.next = none := by
  obtain ⟨_,x,_,_,_,converted,_,_,lost⟩ := cause
  rw [index,simple,eq] at converted
  change some (Objects.Completion.normal n,start) = some (Objects.Completion.normal x,_) at converted
  cases converted
  exact lost

/-- The length change is visible to validation, never to the original
addition. A late rebase would select an index in these examples. -/
theorem grow_offset {m : Nat} (grown : 0 < m) :
    within 0 (.negative 0) m = none ∧ within m (.negative 0) m = some (m-1) := by
  refine ⟨rfl,within_iff.mpr ⟨?_,Nat.sub_lt grown (by decide)⟩⟩
  rw [actual,ite_eq_left grown]

theorem shrink_offset {n : Nat} (shrunk : 1 < n) :
    within n (.negative 0) 1 = none ∧ within 1 (.negative 0) 1 = some 0 := by
  refine ⟨?_,rfl⟩
  cases n with
  | zero => cases shrunk
  | succ m =>
    have large : ¬ m < 1 := Nat.not_lt_of_ge (Nat.le_of_succ_le_succ shrunk)
    rw [within,actual,ite_eq_left (Nat.zero_lt_succ _),Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    exact ite_eq_right large
end JsProof.Test262.TypedWithResize
