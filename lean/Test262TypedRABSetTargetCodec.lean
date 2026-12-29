import Test262TypedRABSetSourceRow
import Test262TypedRABSetTargetLower
import Test262TypedRABSetTargetMiddle
import Test262TypedRABSetTargetUpper

/-!
Extend the common 0…20 image table using short independent
certificates. For each admitted value, encode and decode the actual
destination kind, including the clamped and floating-point cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open ForOf.Resize (scalar conversion)
open TypedArrayIndex (exactCell)

theorem entry_exact (e : Element) {n : Nat} (small : n < 46) :
    exactCell e (scalar e n) = true := by
  rcases Nat.lt_or_ge n 21 with lo|ge
  · exact TypedRABSetSource.exact_entry e lo
  rcases Nat.lt_or_ge n 29 with lt|ge'
  · exact contains (lower e) ge lt
  rcases Nat.lt_or_ge n 37 with lt|ge''
  · exact contains (middle e) ge' lt
  exact contains (upper e) ge'' small

def admitted (xs : List Nat) := xs.all (fun x => decide (x < 46))

theorem exact_rows (e : Element) {xs : List Nat} (small : admitted xs = true) :
    (TypedRABSetSource.entries e xs).all (exactCell e) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [admitted,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at small
    exact Bool.and_eq_true_iff.mpr ⟨entry_exact e small.1,ih small.2⟩
end JsProof.Test262.TypedRABSetTarget
