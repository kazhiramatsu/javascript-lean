import Test262TypedOwnResizeObserve
import Test262TypedArrayWriteSet
import Test262IteratorLocateProbe

/-!
Integer-indexed observations on an unshared, zero-offset fixed length
typed-array view, ECMA-262 (2025) §§10.4.5.3,5–6. Both [[Get]] and
[[HasProperty]] consult the current capacity. The OrdinaryObject
projection and every call hook are arbitrary, including a prototype
chain containing a same-named property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABRestored
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Visits)
open TypedArrayIndex (Snapshot)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrayResize (format)
open IteratorResize (span)
open ForOf.Resize (load scalar conversion)
open Assign (indexKey)

def layout (e : Element) (le : Bool) (n : Nat) : TypedArrayWrite.Layout :=
  ⟨1,⟨e,0,0,some n⟩,le⟩

def state {S : Type} (b : Block) (h : Heap S) : TypedArrayWrite.State S :=
  ⟨.live b.size,b.data,h⟩

def snap (e : Element) (le : Bool) (n : Nat) (b : Block) : Snapshot :=
  ⟨⟨1,⟨e,0,0,some n⟩,.live b.size⟩,le,b.data⟩

variable {e : Element} {le : Bool} {n i v : Nat} {b : Block}

theorem visible (ok : n*e.bytes ≤ b.size) :
    (snap e le n b).record.length = some n := by
  have fits : (TypedArrays.View.mk e 0 0 (some n)).Fits b.size := by
    rw [TypedArrays.fixed_iff (count:=n) rfl]
    exact Nat.zero_add _ ▸ ok
  exact TypedArrays.live_length fits

theorem hidden (short : b.size < n*e.bytes) :
    (snap e le n b).record.length = none := by
  apply (TypedArrays.out_of_bounds (w:=(snap e le n b).record) ?_).1
  change decide (b.size < 0 ∨ b.size < 0 + n*e.bytes) = true
  rw [Nat.zero_add]
  exact decide_eq_true (.inr short)

theorem snapshot_span (e : Element) (le : Bool) (n : Nat) (b : Block) (i : Nat) :
    (snap e le n b).span i = (span e n).span le i := by
  change DataViews.Span.mk 0 (0+i*e.bytes) e.bytes le = _
  rw [Nat.zero_add]
  rfl

theorem snapshot_value (e : Element) (le : Bool) (n : Nat) (b : Block) (i : Nat) :
    (snap e le n b).value i = load e le i b := by
  rw [Snapshot.value,snapshot_span]
  rfl

def Observed (a : Snapshot) (i : Nat) (live : Bool) (value : V) : Prop :=
  ∀ {S : Type} (h : Heap S) (fuel : Nat),
    TypedArrayIndex.has a h (indexKey i) fuel = some live ∧
    ∀ call this, TypedArrayIndex.fetch call a h (indexKey i) this fuel =
      some (.normal value,h)

theorem read (ok : n*e.bytes ≤ b.size) (small : i < 10) (valid : i < n) :
    Observed (snap e le n b) i true (load e le i b) := by
  intro _ h fuel
  let a := snap e le n b
  have kp := TypedSearch.key_proof small
  have hit := kp.valid a.record n (visible ok) valid
  have found := (TypedArrayIndex.present (a:=a) kp.canonical hit h fuel).2
  rw [snapshot_value] at found
  exact found

theorem unavailable (short : b.size < n*e.bytes) (small : i < 10) :
    Observed (snap e le n b) i false .undef := by
  intro _ h fuel
  have miss := TypedJoinGrowth.absent (a:=snap e le n b) small
    (by rw [hidden short];exact Nat.not_lt_zero _)
  exact (TypedArrayIndex.missing (TypedSearch.key_proof small).canonical miss h fuel).2

def Set (e : Element) (le : Bool) (n i v : Nat) (b t : Block) : Prop :=
  t.size = b.size ∧ t.maximum = b.maximum ∧
  ∀ {S : Type} (hook : TypedArrayWrite.Primitive S) call h,
    TypedArrayWrite.setIndexed hook call (layout e le n) (state b h)
      (indexKey i) (.primitive (scalar e v)) (.object 1) =
      some (.normal true,state t h)

theorem cast_ok (e : Element) (v : Nat) :
    TypedArrayWrite.scalar (TypedArrayWrite.isBig e) (scalar e v) =
      some (.normal (scalar e v)) := by cases e <;> rfl

theorem ignored (short : b.size < n*e.bytes) (small : i < 10) :
    Set e le n i v b b := by
  refine ⟨rfl,rfl,?_⟩
  intro _ hook call h
  have miss := TypedJoinGrowth.absent (a:=snap e le n b) small
    (by rw [hidden short];exact Nat.not_lt_zero _)
  exact TypedArrayWrite.indexed_iff.mpr ⟨_,(TypedSearch.key_proof small).canonical,
    .same rfl (.done (.scalar rfl (cast_ok e v))
      (.invalid (TypedArrayIndex.absent_iff.mp miss)))⟩
end JsProof.Test262.TypedRABRestored
