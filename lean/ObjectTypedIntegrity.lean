import ObjectTypedExtensibility
import ObjectIntegrityMutation

/-! Ordinary integrity logic with typed-array prevention. For a
nonshared resizable buffer, IsTypedArrayFixedLength is false regardless
of the current element count or whether the view declares a fixed end. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.IntegrityPrefix
open Extensibility
variable {S : Type}

def resizable : Backing := ⟨false,false⟩

def methods (w : Witness) : Integrity.Ops S :=
  {Integrity.ordinary with
    prevent := fun h i =>
      if i == w.id then Extensibility.prevent w resizable h
      else Integrity.ordinary.prevent h i}

theorem movable (w : Witness) : fixedLength w.view resizable = false := by
  unfold fixedLength
  cases w.view.fixed <;> rfl

theorem denied (h : Heap S) (w : Witness) :
    (methods w).prevent h w.id = some (.normal false,h) := by
  dsimp only [methods]
  rw [ite_eq_left (show (w.id == w.id) = true from Nat.beq_refl _)]
  rw [Extensibility.prevent,movable]; rfl

theorem failed (h : Heap S) (w : Witness) (m : Integrity.Mutation) :
    Integrity.Mutation.run (methods w) h w.id m = some (.typeError,h) :=
  Integrity.Mutation.refused (denied h w) m

theorem frozen (h : Heap S) (w : Witness) :
    Integrity.apply (methods w) h (.object w.id) (.set .frozen) = some (.typeError,h) :=
  failed h w (.set .frozen)

end JsProof.Objects.TypedArrays.IntegrityPrefix
