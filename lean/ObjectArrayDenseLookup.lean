import ObjectArrayDenseForEach

/-! A fresh dense array has no own non-index property other than
length. An ordinary prototype method therefore receives the original
array as receiver even when there are many dense slots. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayCallback.Dense
open Arrays Assign
variable {S : Type} {h : Heap S} {k : Key} {xs : List Value} {n i j : Nat}

def cellAt (n : Nat) (xs : List Value) (k : Key) :=
  ({properties := cells n (xs.map some)} : Object).own k

theorem no_cell (named : k.arrayIndex = none) (fits : n+xs.length ≤ maxLength) :
    cellAt n xs k = none := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at fits
    have small : n < maxLength := Nat.le_trans (Nat.le_add_right _ _) fits
    have diff : k ≠ indexKey n := by
      intro eq
      rw [eq,indexKey_parses small] at named
      cases named
    change (if k = indexKey n then some (.fresh x) else cellAt (n+1) xs k) = none
    rw [ite_eq_right diff,ih fits]

theorem absent (named : k.arrayIndex = none) (other : k ≠ lengthKey)
    (fits : xs.length ≤ maxLength) : (buffer proto xs).own k = none := by
  change (if k = lengthKey then some (lengthDesc xs.length true) else cellAt 0 xs k) = none
  rw [ite_eq_right other]
  exact no_cell named (by rw [Nat.zero_add];exact fits)

theorem inherited (call : Calls S) (named : k.arrayIndex = none) (other : k ≠ lengthKey)
    (fits : xs.length ≤ maxLength) (node : h.node i = some (buffer (some j) xs))
    (parent : h.node j = some o) (slot : o.own k = some (.data v w e c)) :
    Get call h i k (.object i) 2 (.normal v,h) :=
  ⟨_,.parent node (absent named other fits) rfl (.own parent slot),.data⟩

end JsProof.Objects.ArrayCallback.Dense
