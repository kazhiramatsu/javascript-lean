import Test262TypedWindowSizesRead

/-!
Normalize a live witness to the single-view lookup layout. Its inherited
length getter preserves the computed length. A zero-length result has no
own index zero, regardless of the surrounding ordinary object heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowSizes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Row Observed output post rebase Roster roster)
open TypedArrayInstances (Getter)
open TypedArrayStates (target)
open TypedArrayFamily (projection address)

def layout (w : Witness) : Layout :=
  ⟨w.view.element,w.view.offset,w.view.fixed⟩

def Length (w : Witness) (n : Nat) :=
  let l := layout w
  let h := projection l.kind .prototype Getter.length.key
  let k := TypedArrayProperties.propertyKey Getter.length.key
  ∀ fallback : Calls Unit, Get (TypedArrayInstances.dispatch (l.store w.capacity) fallback)
    h (address .prototype l.kind) k target 2 (.normal (TypedArrayBrands.number n),h)

variable {w : Witness} {n : Nat} {le : Bool} {mem : Bytes}

theorem length (size : w.length = some n) : Length w n := by
  refine TypedArrayStates.inherited_getter (l:=layout w) (cap:=w.capacity)
    (g:=.length) (result:=.returned (TypedArrayBrands.number n)) ?_
  change some (TypedArrayBrands.Observation.returned (TypedArrayBrands.number (w.length.getD 0))) = _
  rw [size]
  rfl

def Absent (w : Witness) (le : Bool) (mem : Bytes) :=
  ∀ (S : Type) (h : Heap S),
    TypedArrayIndex.Own ⟨w,le,mem⟩ h (Assign.indexKey 0) none

theorem absent (size : w.length = some 0) : Absent w le mem := by
  intro S h
  have off : (Snapshot.mk w le mem).descriptor (.ofNat 0) = none := by
    refine TypedArrayIndex.absent_iff.mpr (fun i ok => ?_)
    obtain ⟨k,eq,hit⟩ := ok.bound
    have zero := Option.some.inj (eq.symm.trans size)
    subst k
    exact Nat.not_lt_zero _ hit
  rw [← off]
  exact .numeric (TypedSearch.key_proof (i:=0) (by decide)).canonical
end JsProof.Test262.TypedWindowSizes
