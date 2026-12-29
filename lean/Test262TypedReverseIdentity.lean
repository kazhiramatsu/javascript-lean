import Test262TypedReverseRegion

/-!
Sequential visits share the same zero-initialized 64-byte buffer. The first
and second receivers on each visit are fresh full and zero-length views.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)

abbrev Cleared (e : Element) : Row := fun _ => TypedSwaps.zero e

structure Returned (e : Element) (le : Bool) (id n : Nat) (s t : History) : Prop where
  entry : Opened (witness e id n)
  result : Complete (witness e id n) le n n (Cleared e) s t (.object id)
  length : TypedCtorNew.Access (layout e n) capacity .length (number n)
  buffer : TypedCtorNew.Access (layout e n) capacity .buffer (.object bufferId)
  cleared : Blank t

theorem returned {e : Element} {id n : Nat} {len : Option Nat} {s : History}
    (p : Prepared e id n len) (blank : Blank s) (le : Bool) :
    ∃ t, Returned e le id n s t := by
  obtain ⟨t,done⟩ := TypedSwaps.execute (Nat.le_refl _) p.size p.names (blank.cells _ le _)
  exact ⟨t,p.entry,done,p.getters.1,p.getters.2,done.run.blank p.size blank⟩

structure Both (e : Element) (le : Bool) (s t : History) : Prop where
  fullView : Prepared e targetId (full e) none
  emptyView : Prepared e secondId 0 (some 0)
  distinct : Together e (full e) 0
  returns : ∃ r, Returned e le targetId (full e) s r ∧ Returned e le secondId 0 r t
  retained : Blank t

theorem both (e : Element) (le : Bool) {s : History} (before : Blank s) :
    ∃ t, Both e le s t := by
  have a := entire e targetId
  have b := explicitCount e secondId (n:=0) (Nat.zero_le _)
  obtain ⟨r,one⟩ := returned a before le
  obtain ⟨t,two⟩ := returned b one.cleared le
  exact ⟨t,a,b,together a b,⟨r,one,two⟩,two.cleared⟩

inductive Reused (le : Bool) : List Element → History → History → Prop where
  | nil : Reused le [] s s
  | step : Both e le s r → Reused le rest r t → Reused le (e::rest) s t

theorem sequence (le : Bool) (order : List Element) {s : History} (before : Blank s) :
    ∃ t, Reused le order s t ∧ Blank t := by
  induction order generalizing s with
  | nil => exact ⟨s,.nil,before⟩
  | cons e es ih =>
    obtain ⟨r,call⟩ := both e le before
    obtain ⟨t,run,blank⟩ := ih call.retained
    exact ⟨t,.step call run,blank⟩
end JsProof.Test262.TypedReverse
