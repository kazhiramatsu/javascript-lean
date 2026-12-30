import ObjectIntlSanctionedProduct

/-!
The testIntl.js list is traversed once as a dense array, then again for each element. Both operand orders run, even when the operands coincide.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Sanctioned
open Values (Text)
open Catalogue (simple Loop)
open NumberUnit (Legal compound Traversed traversal)

def pairs (x : Text) (ys : List Text) := ys.flatMap fun y => [compound x y,compound y x]
def rows (xs : List Text) := xs.flatMap fun x => x :: pairs x simple
def checks := rows simple

theorem pairCount (x ys) : (pairs x ys).length = 2 * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change ((pairs x ys).length+1)+1 = _
    rw [ih,List.length_cons,Nat.mul_succ]

theorem rowCount (xs) : (rows xs).length = 91 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((x :: pairs x simple) ++ rows xs).length = _
    rw [List.length_append,List.length_cons,pairCount,ih,Nat.add_comm _ (91 * xs.length),
      List.length_cons,Nat.mul_succ]
    rfl

theorem count : checks.length = 4095 := rowCount simple

theorem join {P xs ys} (a : Loop P xs) (b : Loop P ys) : Loop P (xs ++ ys) := by
  induction a with
  | done => exact b
  | next check _ ih => exact .next check ih

theorem both {P : Text → Prop} (step : ∀ s, Legal s → P s) {x ys}
    (left : x ∈ simple) (all : ∀ y ∈ ys, y ∈ simple) : Loop P (pairs x ys) := by
  induction ys with
  | nil => exact .done
  | cons y ys ih =>
    have r := all y (.head _)
    exact .next (step _ (.ratio left r)) (.next (step _ (.ratio r left))
      (ih (fun _ h => all _ (.tail _ h))))

theorem repeated {P : Text → Prop} (step : ∀ s, Legal s → P s) {xs}
    (all : ∀ x ∈ xs, x ∈ simple) : Loop P (rows xs) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    have l := all x (.head _)
    exact .next (step _ (.simpleUnit l)) (join (both step l (ys := simple) (fun _ h => h))
      (ih (fun _ h => all _ (.tail _ h))))

structure Covered (P : Text → Prop) : Prop where
  outer : Traversed (fun x => P x ∧ Traversed (fun y =>
    P (compound x y) ∧ P (compound y x)) simple) simple
  calls : Loop P checks
  total : checks.length = 4095

theorem covered {P : Text → Prop} (step : ∀ s, Legal s → P s) : Covered P := by
  have small : simple.length ≤ 120 := by decide
  exact ⟨traversal small (fun x a => ⟨step _ (.simpleUnit a),traversal small
    (fun y b => ⟨step _ (.ratio a b),step _ (.ratio b a)⟩)⟩),
    repeated step (fun _ h => h),count⟩

theorem accepted : Covered Configured := covered (fun _ ok => configured ok)

end JsProof.Objects.Intl.Sanctioned
