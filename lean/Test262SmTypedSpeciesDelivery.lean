import Test262SmTypedSpeciesCopy

/-!
The same-element branch preserves all bits. The cross-type branch converts each Number in order. Both yield zeroes without touching the original backing store in either byte order.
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

variable {a r : Witness} {n : Nat} {s : Span} {le : Bool}

inductive Transfer (a r : Witness) (s : Span) (le : Bool) : Bytes → Prop where
  | raw : Copied a r s zeros t → Transfer a r s le t
  | numeric : a.view.element ≠ r.view.element →
      Cycle a r le s.first 0 (blank s.count) zeros t →
      Filled r le 0 (blank s.count) zeros t → Transfer a r s le t

structure Delivered (a r : Witness) (s : Span) (le : Bool) (t : Bytes) : Prop where
  trace : Transfer a r s le t
  clean : ∀ i, t a.view.buffer i = 0
  result : TypedSliceCast.Reads r le 0 (blank s.count) t

theorem delivery (source : Numeric a.view.element) (target : Numeric r.view.element)
    (apart : a.view.buffer ≠ r.view.buffer) (input : a.length = some n)
    (output : r.length = some s.count) (small : n ≤ 10) (range : s.first + s.count ≤ n)
    (le : Bool) : ∃ t, Delivered a r s le t := by
  have short := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) range) small
  by_cases same : a.view.element = r.view.element
  · have raw : Copied a r s zeros (clone a r s zeros) := ⟨apart,same.symm,rfl⟩
    refine ⟨_,.raw raw,raw.preserves,?_⟩
    intro i x pos
    have lt := TypedArrayIndex.in_range.mp ⟨x,pos⟩
    rw [SmTypedDense.size] at lt
    rw [Nat.zero_add,SmTypedDense.found pos]
    change (TypedArrayResize.format r.view.element).decode
      ((TypedArrays.Transfer.lane r.view le i).read (clone a r s zeros)) = _
    rw [raw.bits lt,SmTypedDense.zero_read]
    exact target.decode
  · have count : (blank s.count).length = s.count := SmTypedDense.size _
    have room : s.first+(blank s.count).length ≤ n := by rw [count]; exact range
    have fit : 0+(blank s.count).length ≤ s.count := by rw [Nat.zero_add,count]; exact Nat.le_refl _
    obtain ⟨t,cycle,write,kept⟩ := cast apart input output small short room fit
      (read_zero source le _ _) (zeros_fit target _)
    exact ⟨t,.numeric same cycle write,kept _ apart,fun _ _ hit => write.read hit⟩

end JsProof.Test262.SmTypedSpecies
