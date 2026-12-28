import ObjectArraySortDenseWrite

/-!
Arbitrary-length dense writeback. All already written cells are
preserved by every subsequent write. All element objects are framed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySort.Dense
open Values

variable {S : Type} {h t : Heap S} {i k n : Nat}

def Filled (h : Heap S) (i k : Nat) (xs : List Value) :=
  ∀ j x, Arrays.slot (xs.map some) j = some x → field h i (k+j) = some (.fresh x)

theorem store (call : Calls S) (shape : Shape h i n) (xs : List Value)
    (room : k + xs.length ≤ n) :
    ∃ t, ArrayRange.Steps (actions call) h (puts i k xs) (.normal (),t) ∧ Shape t i n ∧
      Framed h t i ∧ (∀ j, j < k → field t i j = field h i j) ∧ Filled t i k xs := by
  induction xs generalizing h k with
  | nil =>
    refine ⟨h,.done,shape,Framed.id,fun _ _ => rfl,?_⟩
    intro j x bad;cases bad
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at room
    have bound : k < n := Nat.le_trans (Nat.le_add_right (k+1) _) room
    obtain ⟨u,write,valid,frame,cell,prior⟩ := update call shape bound x
    obtain ⟨t,steps,endShape,preserved,first,tail⟩ := ih valid room
    refine ⟨t,.more write steps,endShape,?_,?_,?_⟩
    · exact frame.trans preserved
    · intro j lt
      exact (first j (Nat.lt_succ_of_lt lt)).trans
        (prior j (Nat.lt_trans lt bound) (Nat.ne_of_lt lt))
    · intro j v atIndex
      cases j with
      | zero =>
        cases atIndex
        exact (first k (Nat.lt_succ_self k)).trans cell
      | succ j =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact tail j v atIndex

theorem store_all (call : Calls S) (shape : Shape h i n) {xs : List Value}
    (full : xs.length = n) :
    ∃ t, ArrayRange.Steps (actions call) h (puts i 0 xs) (.normal (),t) ∧ Shape t i n ∧
      Framed h t i ∧ Filled t i 0 xs := by
  have room : 0+xs.length ≤ n := by rw [Nat.zero_add,full];exact Nat.le_refl _
  obtain ⟨t,steps,done,frame,_,filled⟩ := store call shape xs room
  exact ⟨t,steps,done,frame,filled⟩

end JsProof.Objects.ArraySort.Dense
