import JTotal
import Test262Reflexivity

/-!
Compute the sortedness of the operation catalog once. Adjacent *strict*
order on (name, arity) rules out duplicates even across block boundaries.
Extract the same individual find? equalities used by the dispatcher.
-/
namespace JsProof.JSCert.Typed.Total.Index
open Concrete
set_option Elab.async false
abbrev Entry := String × Nat × String

def lex (x y : String) : Bool :=
  decide (x.toByteArray.data.toList < y.toByteArray.data.toList)

theorem lex_iff {x y : String} : lex x y = true ↔ x < y := by
  rw [lex,decide_eq_true_eq,Array.lt_toList,ByteArray.data_lt_data]
  rfl

def earlier (x y : Entry) : Bool :=
  lex x.1 y.1 || (x.1 == y.1 && x.2.1 < y.2.1)

theorem earlier_iff {x y : Entry} : earlier x y = true ↔
    x.1 < y.1 ∨ x.1 = y.1 ∧ x.2.1 < y.2.1 := by
  simp [earlier,lex_iff]

theorem trans {x y z : Entry} (a : earlier x y) (b : earlier y z) : earlier x z := by
  rw [earlier_iff] at a b ⊢
  rcases a with h|⟨e,h⟩ <;> rcases b with i|⟨f,i⟩
  · exact .inl (Std.lt_trans h i)
  · exact .inl (f ▸ h)
  · exact .inl (e.symm ▸ i)
  · exact .inr ⟨e.trans f,Nat.lt_trans h i⟩

def adjacent : List Entry → Bool
  | [] | [_] => true
  | x :: y :: xs => earlier x y && adjacent (y :: xs)

theorem join (xs : List Entry) (y : Entry) (ys : List Entry)
    (left : adjacent (xs ++ [y])) (right : adjacent (y :: ys)) :
    adjacent (xs ++ (y :: ys)) := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [List.cons_append,List.nil_append,adjacent,Bool.and_eq_true]
      rw [List.cons_append,List.nil_append,adjacent,Bool.and_eq_true] at left
      exact ⟨left.1,right⟩
    | cons z zs =>
      simp only [List.cons_append,adjacent,Bool.and_eq_true] at left ⊢
      exact ⟨left.1,ih left.2⟩

theorem joinBlock (xs ys : List Entry)
    (start : adjacent (xs ++ ys.take 1)) (tail : adjacent ys) : adjacent (xs ++ ys) := by
  cases ys with
  | nil => exact start
  | cons y ys => exact join xs y ys start tail

theorem ordered : ∀ {xs : List Entry}, adjacent xs = true → xs.Pairwise (fun x y => earlier x y) := by
  intro xs
  induction xs with
  | nil => exact fun _ => .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact fun _ => .cons (by simp) .nil
    | cons y ys =>
      rw [adjacent,Bool.and_eq_true]
      rintro ⟨xy,tail⟩
      have rest := ih tail
      refine .cons (fun z hz => ?_) rest
      rcases List.mem_cons.mp hz with rfl|hz
      · exact xy
      exact trans xy ((List.pairwise_cons.mp rest).1 z hz)

theorem found {xs : List Entry} (order : xs.Pairwise (fun x y => earlier x y))
    {x : Entry} (mem : x ∈ xs) :
    xs.find? (fun (name,m,_) => name == x.1 && m == x.2.1) = some x := by
  induction order with
  | nil => cases mem
  | @cons y ys lt _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · simp
    · apply (List.find?_cons_of_neg _).trans (ih mem)
      have a := earlier_iff.mp (lt _ mem)
      simp only [Bool.and_eq_true,beq_iff_eq]
      rintro ⟨e,m⟩
      rw [e,m] at a
      exact a.elim Std.lt_irrefl (fun h => Nat.lt_irrefl _ h.2)

def Correct (x : Entry) := route x.1 x.2.1 = some x

def Each {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ Each p xs

theorem each {α : Type} {p : α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, p x) : Each p xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    exact ⟨h x (.head _),ih (fun y a => h y (.tail _ a))⟩

theorem certify (parts : List (List Entry)) (same : catalog = parts.flatten)
    (sorted : adjacent parts.flatten) : Each (Each Correct) parts := by
  have order := ordered sorted
  apply each
  intro block blockMem
  apply each
  intro x xMem
  unfold Correct route
  rw [same]
  exact found order (List.mem_flatten.mpr ⟨block,blockMem,xMem⟩)
theorem duplicate_key :
    adjacent [("apply",2,"node"), ("apply",2,"compute")] = false := by kernel_rfl

theorem swapped_rows :
    adjacent [("value",1,"node"), ("apply",2,"node")] = false := by kernel_rfl

theorem multiple_arities :
    adjacent [("apply",1,"compute"), ("apply",2,"node")] = true := by kernel_rfl

end JsProof.JSCert.Typed.Total.Index
