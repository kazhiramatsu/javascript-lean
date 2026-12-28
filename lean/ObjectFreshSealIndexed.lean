import ObjectFreshSeal
import ObjectTypedArray

/-! ECMA-262 2025 §§10.4.5.1, 10.4.5.8 and 10.4.5.15. A fresh
zero-length TypedArray has a live, fixed buffer, no integer names
and no ordinary own names. Nonempty arrays never take the ordinary
path for indices. A failed prevention precedes even the key query. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Integrity.Fresh
open TypedArrays (Witness Element)
variable {S : Type} {h : Heap S} {i b : ObjectId} {o : Object}

def stableLength (w : Witness) (fixedBuffer shared : Bool) :=
  w.view.fixed.isSome && (fixedBuffer || shared)

def indexed (w : Witness) (fixedBuffer shared : Bool) : Ops S :=
  { ordinary with
    prevent := fun h i => do
      guard (i == w.id)
      if stableLength w fixedBuffer shared then ordinary.prevent h i
      else pure (.normal false,h)
    keys := fun h i => do
      guard (i == w.id && w.length == some 0)
      let o ← h.node i
      guard (o.properties.isEmpty)
      pure (.normal [],h)
    own := fun _ _ _ => none
    define := fun _ _ _ _ => none }

theorem variable_rejected (w : Witness) (fixed shared : Bool)
    (unstable : stableLength w fixed shared = false) (h : Heap S) :
    Integrity.apply (indexed w fixed shared) h (.object w.id) (.set .sealed) = some (.typeError,h) := by
  have no : (indexed w fixed shared).prevent h w.id = some (.normal false,h) := by
    dsimp only [indexed]
    rw [show (w.id == w.id) = true from Nat.beq_refl _,unstable]
    rfl
  exact (prevention_failed no .sealed).2

def zeroView (i b : ObjectId) (e : Element) : Witness :=
  ⟨i,⟨e,b,0,some 0⟩,.live 0⟩

theorem live_zero (e : Element) :
    (zeroView i b e).outOfBounds = false ∧ (zeroView i b e).length = some 0 := by
  cases e <;> exact ⟨rfl,rfl⟩

theorem no_ordinary_fallback (w : Witness) (h : Heap S)
    (bad : (w.length == some 0) = false) :
    (indexed w true false).keys h w.id = none := by
  dsimp only [indexed]
  rw [bad,show (w.id == w.id) = true from Nat.beq_refl _]
  rfl

theorem on_zero (slot : h.node i = some o) (empty : o.properties = [])
    (e : Element) (b : ObjectId) :
    Seals (indexed (zeroView i b e) true false) h i i o := by
  apply on_empty slot empty
  · dsimp only [indexed]
    rw [show (i == (zeroView i b e).id) = true from Nat.beq_refl _]
    change ordinary.prevent h i = _
    dsimp only [ordinary]
    rw [slot]
    rfl
  · have len := (live_zero (i := i) (b := b) e).2
    have unique : (close o).properties = [] := empty
    dsimp only [indexed]
    rw [len,Heap.node_setNode slot]
    have same : (i == (zeroView i b e).id) = true := Nat.beq_refl _
    rw [same]
    change ((do
      guard ((close o).properties.isEmpty)
      pure (.normal [],h.setNode i (close o))) : Option (Outcome S (List Key))) = _
    rw [unique]
    rfl

end JsProof.Objects.Integrity.Fresh
