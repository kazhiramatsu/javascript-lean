import ObjectForInExact
import Test262PropertyHelper

/-!
Connect the original propertyHelper.js membership relation to
the exact ordered enumeration, preserving its ordinary-object scope.
No descriptor reads or writes from propertyHelper are replayed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInOrder
open JsProof.Objects.ForIn (Visible Walk still start)
open JsProof.Values (Text)
open Properties (Enumerates)

variable {S : Type} {h t : Objects.Heap S} {i : Objects.ObjectId} {k : Objects.Key}
  {name : Text} {ks : List Text}

theorem witness (old : Enumerates h i k) :
    ∃ name, k = .string name ∧ Visible h (some i) name := by
  induction old with
  | own node desc enabled =>
    exact ⟨_,rfl,(Objects.ForIn.own_visible node desc).mpr enabled⟩
  | parent node missing link tail ih =>
    obtain ⟨name,rfl,visible⟩ := ih
    refine ⟨name,rfl,(Objects.ForIn.parent_visible node missing).mpr ?_⟩
    rw [link]
    exact visible

theorem member (visible : Visible h (some i) name) : Enumerates h i (.string name) := by
  obtain ⟨id,n,owner,d,eq,searched,yes⟩ := visible
  cases eq
  induction n generalizing i with
  | zero => cases searched
  | succ n ih =>
    cases searched with
    | own node entry => exact .own node entry yes
    | parent node missing link rest => exact .parent node missing link (ih rest)

theorem property_iff (processed : Walk still h (start i) ks t) (k : Objects.Key) :
    Enumerates h i k ↔ ∃ name ∈ ks, k = .string name := by
  have exactNames := (processed.exact i).2.2
  constructor
  · intro old
    obtain ⟨name,rfl,visible⟩ := witness old
    exact ⟨name,(exactNames name).mpr visible,rfl⟩
  · rintro ⟨name,present,rfl⟩
    exact member ((exactNames name).mp present)

theorem no_symbol {id : Objects.SymbolId} : ¬ Enumerates h i (.symbol id) := by
  intro found
  obtain ⟨_,eq,_⟩ := witness found
  cases eq

end JsProof.Test262.ForInOrder
