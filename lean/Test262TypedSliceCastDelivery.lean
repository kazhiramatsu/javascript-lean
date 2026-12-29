import Test262TypedSliceCastConvert
import Test262TypedSliceCastWindow

/-!
Reindex the initial source block into the species heap. The other
intrinsic creates a new zeroed buffer. The integer-indexed reads and
writes prove the final comparison on the actual result. Substituting
a same-type octet copy would not give this certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCast
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory address)
open ByteConversions (Column atIndex)
open TypedSpecies (Input original sourceBuffer outputBuffer resultId customId)
open TypedArrayIndex (Prepared Snapshot)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedArrayIndex (Filled)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSetSameResize (exact)
open TypedArrays.Window (Prepared Invoked)
open TypedSetCopy (slots load Pair)

def begun (mem : Bytes) : Bytes := fun j i =>
  if j = sourceBuffer then mem TypedArrayStates.bufferId i else 0

def readBuffer (fields : TypedArrays.Slots) (id : Nat) : Option Nat :=
  (TypedArrays.read fields (.object id)).map fun p => p.2.buffer

structure Delivery (a b : Witness) (le : Bool) (mem : Bytes) (xs : Column) : Prop where
  kind : a.view.element ≠ b.view.element
  initial : Reads a le 0 xs (begun mem)
  clear : ∀ i, begun mem b.view.buffer i = 0
  distinct : a.view.buffer ≠ b.view.buffer
  writes : ∃ t, Cycle a b le 0 xs (begun mem) t ∧
    Filled b le 0 xs (begun mem) t ∧
    (∀ i, t a.view.buffer i = mem TypedArrayStates.bufferId i) ∧
    b.length = some xs.length ∧ TypedSpan.Indexed b le t xs
  buffers : readBuffer (slots a b) b.id = some outputBuffer ∧
    readBuffer (slots a b) a.id = some sourceBuffer ∧ outputBuffer ≠ sourceBuffer

variable {p : Program} {k alt : Element} {f : Factory} {le : Bool} {mem : Bytes}

theorem read_source (ready : TypedArrayIndex.Prepared p.sample k f le mem) :
    Reads (original p k f) le 0 p.cells (begun mem) := by
  intro j v present
  rw [Nat.zero_add]
  exact ready.liveValue rfl j present

theorem delivery (ready : TypedArrayIndex.Prepared p.sample k f le mem)
    (limit : p.cells.length ≤ 10) (diff : k ≠ alt)
    (can : p.cells.all (exact alt) = true)
    (pair : Pair (original p k f) (fresh alt p.cells.length) p.cells.length p.cells.length) :
    Delivery (original p k f) (fresh alt p.cells.length) le mem p.cells := by
  let a := original p k f
  let b := fresh alt p.cells.length
  have input := read_source ready
  have apart : a.view.buffer ≠ b.view.buffer := show (11 : Nat) ≠ 13 by decide
  obtain ⟨t,filled,done,stable⟩ :=
    converted apart pair.source.size pair.target.size limit (Nat.le_of_eq (Nat.zero_add _)) input can
  refine ⟨diff,input,fun _ => rfl,apart,⟨t,done,filled,fun i => stable _ apart i,pair.target.size,
    TypedSpan.indexed pair.target.size limit ?_⟩,rfl,rfl,by decide⟩
  intro i x seen
  have got := filled.read seen
  rw [Nat.zero_add] at got
  exact got
end JsProof.Test262.TypedSliceCast
