import Test262SmTypedSpeciesDelivery
import Test262SmTypedReverseDeep

/-!
Deep equality on a separate fresh view. Include ordered property enumeration and iterator reads for Float16Array in the pinned helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSpecies
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (Arguments Produced big)
open ByteConversions (Column atIndex)
open TypedSpecies (Memory Changed call selection symbol customId sourceBuffer outputBuffer resultId)
open TypedSpeciesDefault (fresh fresh_length)
open SpeciesConstructor (Selected ctorKey)

open DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot region Filled)
open SmTypedDense (blank Numeric)
open SmTypedSeries (cell)
open TypedArrays.Window (Span Copied clone)
open TypedSliceCast (Gets)
open TypedSetSameResize (OwnWrite exact)

open TypedArrays.Keys (plan emit active)
open SmTypedReverse (Exposes Compared)

variable {a : Witness} {le : Bool} {t : Bytes} {xs : Column} {k : Element}

-- Produce the indexed, structural and iterable observations on a completed
-- memory without requiring a particular history of stores.
theorem exposes (stored : TypedSliceCast.Reads a le 0 xs t)
    (size : a.length = some xs.length) (short : xs.length ≤ 10) :
    Exposes ⟨a,le,t⟩ xs := by
  have here : ∀ i x, atIndex xs i = some x →
      (Snapshot.mk a le t).value i = .primitive x := by
    intro i x hit
    have r := stored i x hit
    rw [Nat.zero_add] at r;exact r
  refine ⟨size,TypedRange.indexed size short here,?_,?_,
    SmTypedWalk.allSteps _ stored size short⟩
  · change (plan a {}).expand = _
    rw [active size]
    rfl
  · intro i x hit S h
    have index := SmTypedClone.within hit
    have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le index short)
    have ok := (TypedArrayIndex.present (a:=⟨a,le,t⟩)
      key.canonical (key.valid _ _ size index) h 0).1
    rw [here i x hit] at ok
    exact ok

def comparison (k : Element) (n : Nat) : Witness :=
  ⟨18,⟨k,19,0,some n⟩,.live (n*k.bytes)⟩

theorem compared {n : Nat} {s : Span}
    (done : Delivered a (fresh k s.count) s le t) (ok : Numeric k)
    (count : s.count = n) (short : n ≤ 10) :
    Compared k ⟨fresh k s.count,le,t⟩ ⟨comparison k n,le,zeros⟩ (blank n) := by
  cases count
  have size : (fresh k s.count).length = some (blank s.count).length := by
    rw [SmTypedDense.size,fresh_length]
  have fit : (blank s.count).length ≤ 10 := by rw [SmTypedDense.size];exact short
  exact SmTypedReverse.compare (exposes done.result size fit)
    (exposes (a:=comparison k s.count) (read_zero (a:=comparison k s.count) ok le 0 s.count) size fit) rfl rfl

theorem no_alias (k : Element) (n : Nat) :
    (fresh k n).id ≠ (comparison k n).id ∧
    (fresh k n).view.buffer ≠ (comparison k n).view.buffer :=
  ⟨show 10 ≠ 18 by decide,show 13 ≠ 19 by decide⟩

end JsProof.Test262.SmTypedSpecies
