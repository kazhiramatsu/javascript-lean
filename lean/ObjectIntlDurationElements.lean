import ObjectIntlListParts

/-!
A ListFormat template, even one whose placeholders are reversed, supplies exactly one element position per input string. PartitionDurationFormatPattern walks these positions by index and the Test262 helper shifts from the front.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open ListParts (Part Parts Select Template fragment combine parts)
open Values (Text)
def count : Parts → Nat
  | [] => 0
  | .literal _::ps => count ps
  | .element _::ps => (count ps).succ

theorem count_append (xs ys : Parts) : count (xs ++ ys) = count xs + count ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons p xs ih =>
    cases p with
    | literal => exact ih
    | element =>
      change (count (xs ++ ys)).succ = (count xs).succ + count ys
      rw [ih,Nat.succ_add]

theorem count_fragment (s : Text) : count (fragment s) = 0 := by cases s <;> rfl

theorem count_combined (p : Template) (s : Text) (ps : Parts) :
    count (combine p s ps) = (count ps).succ := by
  unfold combine
  dsimp only
  rw [count_append,count_append,count_append,count_append,count_fragment,count_fragment,
    count_fragment,Nat.zero_add,Nat.add_zero,Nat.add_zero]
  cases p.reverse
  · change 1 + count ps = _
    rw [Nat.add_comm]
  · rfl

theorem count_parts (choose : Select) (outer : Bool) (items : StringList.Items) :
    count (parts choose outer items) = items.length := by
  induction items generalizing outer with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [parts,count_combined,ih];rfl

end JsProof.Objects.Intl.Duration.Render
