import FlowTypedImmutableTransfer
import FlowTypedStorageIndexed
import FlowTypedCallbackInit
import FlowTypedViewValidation
import Test262TypedImmutableGatePrepare

/-! Transfer the exact image produced by a fill. The earlier byte
model represents a nonempty final write by its pointwise effects.
An empty fill preserves the byte function itself. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableTrial
open Objects.TypedArrays.Immutable (Access World Protection Method)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes zeros)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open ByteConversions (Column)
open TypedArrayFamily (Family Factory Features)
variable {e : Element} {le : Bool} {m : Method} {w : World} {n i : Nat}
  {s t : Bytes} {xs ys : Column} {x : Datum}
open TypedImmutableGate (Built Prepared full initial slots)
open TypedFill (Same fill filled canonical filled_image)
open TypedStorage (Indexed indexed_iff)
open Flow.TypedLocks (move move_iff)

def Loaded (e : Element) (le : Bool) (xs : Column) (i : Nat) (s : Bytes) :=
  (∃ mem, Trace (fill (full e xs.length i) le 0 xs) zeros () mem ∧
    Same mem s ∧ (xs = [] → s = mem)) ∧ Indexed (full e xs.length i) le s xs

theorem loaded_iff : Loaded e le xs i s ↔ Built e le xs i s := by
  constructor
  · rintro ⟨⟨mem,run,same,empty⟩,read⟩
    exact ⟨filled_image (filled run) same empty,indexed_iff.mp read⟩
  · intro ok
    obtain ⟨mem,run,same⟩ := canonical ok.writes
    refine ⟨⟨mem,run,same,?_⟩,indexed_iff.mpr ok.indexed⟩
    intro empty
    have left := filled run
    have right := ok.writes
    rw [empty] at left right
    cases left
    cases right
    rfl

def Moved (e : Element) (le : Bool) (xs : Column) (w : World) :=
  (∃ s, Loaded e le xs 0 s ∧
    Trace (move (full e xs.length 0) (full e xs.length 1) xs.length)
      (initial e xs.length s) () w) ∧
  w.locked 2 = true ∧
  Trace (Flow.TypedValidation.enter (slots e xs.length) w.load (.object 3)) ()
    (.normal (full e xs.length 1)) () ∧
  Indexed (full e xs.length 1) le w.bytes xs

theorem moved_iff : Moved e le xs w ↔ Prepared e le xs w := by
  constructor
  · rintro ⟨⟨mem,load,run⟩,locked,access,view⟩
    exact ⟨⟨mem,loaded_iff.mp load,move_iff.mp run⟩,locked,
      Flow.TypedValidation.enter_iff.mp access,indexed_iff.mp view⟩
  · intro ok
    obtain ⟨mem,load,run⟩ := ok.data
    exact ⟨⟨mem,loaded_iff.mpr load,move_iff.mpr run⟩,ok.protectedBytes,
      Flow.TypedValidation.enter_iff.mpr ok.valid,indexed_iff.mpr ok.indexed⟩

theorem retained (ok : Moved e le xs w) :
    w.load 0 = .detached ∧ w.locked 2 = true ∧ ∃ s,
      Trace (fill (full e xs.length 0) le 0 xs) zeros () s ∧
      ∀ i, i < (full e xs.length 0).byteLength → w.bytes 2 i = s 0 i := by
  obtain ⟨h,⟨⟨s,writes,same,_⟩,_⟩,copy⟩ := ok.1
  have transfer := move_iff.mp copy
  exact ⟨transfer.sourceGone,ok.2.1,s,writes,fun i live =>
    (transfer.byte live).trans (same _ _).symm⟩

end JsProof.Test262.ImmutableTrial
