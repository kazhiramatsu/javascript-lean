import Test262TypedSpeciesIdentityMemory

/-!
For slice, the copied byte window decodes to the input suffix even
on little-endian hosts. For subarray the same suffix is read through
a shifted view of the original storage with no intervening writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesIdentity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)
open TypedSpeciesCount (Operation Body Applied image computed collected Collected Created
  callArgs map_length blank Copied copyWindow copied)
open TypedArrayIndex (Filled exactCell)
open TypedSpeciesRegionArgs (sliced sliced_length)

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem post : Bytes}

theorem observed_copy (ready : Prepared a.sample k f le mem) {start : Nat}
    (moved : Copied mem k start (a.cells.drop start).length post) :
    Observed (fresh k (a.cells.drop start).length) le post (a.cells.drop start) := by
  refine ⟨fresh_length ..,?_⟩
  intro i x found
  have bound := (TypedArrayIndex.in_range (xs:=a.cells.drop start) (i:=i)).mp ⟨x,found⟩
  have got := ready.liveValue rfl (start+i) (drop_index found)
  rw [← got]
  change (TypedArrayResize.format k).decode (DataViews.pack (post outputBuffer) le
    (0+i*k.bytes) k.bytes) = (TypedArrayResize.format k).decode
      (DataViews.pack (mem TypedArrayStates.bufferId) le (0+(start+i)*k.bytes) k.bytes)
  rw [Nat.zero_add,Nat.zero_add,Nat.add_mul]
  apply congrArg (TypedArrayResize.format k).decode
  apply packed
  intro j inside
  rw [Nat.add_assoc]
  have one : i*k.bytes+j < (i+1)*k.bytes := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left inside _
  exact moved.copied _ (Nat.lt_of_lt_of_le one (Nat.mul_le_mul_right _ bound))

def aliased (mem : Bytes) : Bytes := fun j =>
  if j = sourceBuffer then mem TypedArrayStates.bufferId else mem j

theorem alias (mem : Bytes) (i : Nat) :
    aliased mem sourceBuffer i = mem TypedArrayStates.bufferId i := rfl

theorem observed_view (ready : Prepared a.sample k f le mem) {n}
    (size : a.cells.length = n+1) :
    Observed (sliced k (tracks f) n) le (aliased mem) (a.cells.drop 1) := by
  refine ⟨?_,?_⟩
  · rw [sliced_length,List.length_drop,size]
    rfl
  intro i x found
  have got := ready.liveValue rfl (1+i) (drop_index found)
  rw [← got]
  change (TypedArrayResize.format k).decode (DataViews.pack (mem TypedArrayStates.bufferId) le
    (k.bytes+i*k.bytes) k.bytes) = (TypedArrayResize.format k).decode
      (DataViews.pack (mem TypedArrayStates.bufferId) le (0+(1+i)*k.bytes) k.bytes)
  rw [Nat.zero_add,Nat.add_mul,Nat.one_mul]

theorem carry {xs : Column} (encoded : xs.all (exactCell k) = true)
    (le : Bool) (mem : Bytes) :
    ∃ t, Filled (fresh k xs.length) le 0 xs (blank mem) t ∧
      Observed (fresh k xs.length) le t xs := by
  obtain ⟨t,stored⟩ := TypedArrayIndex.fill (w:=fresh k xs.length) encoded le 0 (blank mem)
  exact ⟨t,stored,contents stored (fresh_length ..)⟩

theorem update {xs previous : Column}
    (initial : previous.all (exactCell k) = true)
    (encoded : xs.all (exactCell k) = true)
    (fits : xs.length ≤ previous.length) (le : Bool) (mem : Bytes) :
    let out := fresh k previous.length
    ∃ t u, Filled out le 0 previous (blank mem) t ∧ Filled out le 0 xs t u ∧
      Observed out le u (replace xs previous) := by
  obtain ⟨t,prior,_⟩ := carry initial le mem
  obtain ⟨u,stored⟩ := TypedArrayIndex.fill (w:=fresh k previous.length) encoded le 0 t
  exact ⟨t,u,prior,stored,replaced prior stored (fresh_length ..) fits⟩
end JsProof.Test262.TypedSpeciesIdentity
