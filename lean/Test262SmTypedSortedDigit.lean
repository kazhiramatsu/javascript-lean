import Test262SmTypedSortedBlock
import Test262TypedSortStableCodec
import Test262SmTypedCell

/-!
The same canonical numeric spelling supports a property read and the decimal interpolation in the optional assertion message.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
open Objects
open Values (Number)
open TypedColumn (Normalized)
open SmTypedSeries


open TypedSortStable (in_window)
open TypedArrayIndex (Classified)

theorem digit {i : Nat} (small : i < 256) :
    TypedSearch.KeyProof i ∧ TypedColumn.Converts .int32 (cell i) (cell i) := by
  by_cases low : i < 128
  · exact ⟨TypedSortStable.named low,TypedSortStable.exact TypedSortStable.int32_all low⟩
  have ok : check i = true := in_window block128_128.valid (Nat.le_of_not_lt low) small
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨name,store⟩ := ok
  rw [TypedSortStable.preserved,decide_eq_true_eq] at store
  exact ⟨TypedIndices.key name,TypedColumn.lane_iff.mp store⟩

def Small (xs : List Nat) := ∀ x ∈ xs, x < 256

theorem stored {xs : List Nat} (small : Small xs) :
    Normalized .int32 (xs.map cell) (xs.map cell) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (digit (small x (.head _))).2 (ih (fun i h => small i (.tail _ h)))

theorem decimal {i : Nat} (small : i < 256) :
    ∃ s, Assign.indexKey i = .string s ∧ NumberText.render (.ofNat i) = some s ∧
      NumericText.toNumber s = some (.ofNat i) := by
  have route := (digit small).1.canonical
  generalize eq : Assign.indexKey i = k at route
  cases k with
  | symbol _ => cases route
  | string s =>
    refine ⟨s,rfl,?_⟩
    have nz : Number.ofNat i ≠ .negZero := by
      unfold Number.ofNat Number.fromMagnitude
      split <;> intro equality <;> cases equality
    generalize Number.ofNat i = n at nz route ⊢
    cases route with
    | minus => exact False.elim (nz rfl)
    | exact _ number rendered => exact ⟨rendered,number⟩

def digits (n : Nat) : Values.Text := (Nat.toDigits 10 n).map Char.toNat

theorem render (small : n < 256) : NumberText.render (.ofNat n) = some (digits n) := by
  obtain ⟨s,key,printed,_⟩ := decimal small
  have eq : digits n = s := Key.string.inj key
  rw [eq]
  exact printed

end JsProof.Test262.SmTypedSorted
