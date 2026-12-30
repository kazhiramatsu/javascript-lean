import ObjectIntlSupportedArray

/-!
Two array comparisons use different expected-value sources. A fresh
literal allocates after the result. An existing request list is
preserved across both options and result allocations. Each comparison
reads length and the same indexed data on the two arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SupportedAll
open Values (Text)
open Canonical (Tags output normal)
open Filter (Choice Memory)
open Locales (text)
open Assign (lengthKey indexKey)
open ArrayCallback (indexValue)

def Reads (h : Memory) (i : ObjectId) (k : Key) (v : Value) : Prop :=
  ∀ call, Get call h i k (.object i) 1 (.normal v,h)

structure Same (h : Memory) (i j : Nat) (xs : Tags) : Prop where
  separate : i ≠ j
  sizes : Reads h i lengthKey (indexValue xs.length) ∧ Reads h j lengthKey (indexValue xs.length)
  entries : ∀ n v, n < xs.length → Arrays.slot ((xs.map text).map some) n = some v →
    Reads h i (indexKey n) v ∧ Reads h j (indexKey n) v

theorem same {h : Memory} {i j} {xs : Tags}
    (left : h.node i = some (output 5 xs))
    (right : h.node j = some (output 5 xs))
    (apart : i ≠ j) (small : xs.length ≤ Arrays.maxLength) : Same h i j xs := by
  have size : (output 5 xs).own lengthKey = some (.data (indexValue xs.length) true false false) := by
    unfold output ArrayCallback.Dense.buffer
    rw [List.length_map]; rfl
  refine ⟨apart,⟨fun _ => ⟨_,.own left size,.data⟩,fun _ => ⟨_,.own right size,.data⟩⟩,?_⟩
  intro n v below slot
  have key := ((Canonical.created 5 h small).indexed n v below slot).1
  exact ⟨fun _ => ⟨_,.own left key,.data⟩,fun _ => ⟨_,.own right key,.data⟩⟩

theorem literal {h : Memory} {f m c xs} (small : xs.length ≤ Arrays.maxLength)
    (actual : Answer h f m c xs) :
    Same (temporary (result h c xs) xs) (done h c xs).nodes.length
      (result h c xs).nodes.length xs := by
  refine same (Heap.allocate_preserves actual.created.node _) (Heap.node_allocate _ _) ?_ small
  change (done h c xs).nodes.length ≠ ((done h c xs).nodes ++ [output 5 xs]).length
  rw [List.length_append]
  exact Nat.ne_of_lt (Nat.lt_succ_self _)

theorem original {h : Memory} {f m c xs} (small : xs.length ≤ Arrays.maxLength)
    (actual : Answer h f m c xs) :
    Same (result h c xs) (done h c xs).nodes.length h.nodes.length xs := by
  have input := Heap.node_allocate h (output 5 xs)
  have retained : (result h c xs).node h.nodes.length = some (output 5 xs) :=
    Heap.allocate_preserves (Heap.allocate_preserves input _) _
  refine same actual.created.node retained ?_ small
  change ((h.nodes ++ [output 5 xs]) ++ [c.options]).length ≠ h.nodes.length
  rw [List.length_append,List.length_append]
  exact Ne.symm (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)))

end JsProof.Objects.Intl.SupportedAll
