import ObjectIntlTagBaseVisits

/-!
The entry loop produces a fresh singleton and a fresh result array for
each service call. Later invocations use the previous result heap.
Ordinary pair properties survive every visit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagBase
open Values (Text)
open ArrayCallback.Dense.Effects (Keeps)
open TagOrder (table)
open TagAlias (invoke singleton)
open Locales (text)

variable {S : Type}
inductive Checked (call : Calls S) (ops : Strings.Ops S) (p q : Nat) :
    Pairs → Heap S → Heap S → Prop where
  | done : Checked call ops p q [] h h
  | next {x y : Text} {h u t : Heap S} {j : Nat} :
      reference y = true → Matched x y →
      TagAlias.invoke resolver call ops h p q x = some (.normal (.object j),u) →
      Get call u j Assign.lengthKey (.object j) 1 (.normal (ArrayCallback.indexValue 1),u) →
      Get call u j (Assign.indexKey 0) (.object j) 1 (.normal (text y),u) →
      Keeps h u → Checked call ops p q xs u t → Checked call ops p q ((x,y)::xs) h t

variable {xs : Pairs}
theorem checked (call : Calls S) (ops : Strings.Ops S) (p q : Nat)
    (ok : xs.all positive = true) (h : Heap S) :
    ∃ t, Checked call ops p q xs h t ∧ Keeps h t := by
  induction xs generalizing h with
  | nil => exact ⟨h,.done,fun u => u⟩
  | cons pair xs ih =>
    obtain ⟨x,y⟩ := pair
    rw [List.all_cons,Bool.and_eq_true] at ok
    have m := matched ok.1
    let u := singleton p h x
    have result := m.returned
    obtain ⟨t,rest,keep⟩ := ih ok.2 (ended p h x y)
    exact ⟨t,.next (Bool.and_eq_true _ _ |>.mp ok.1).1 m (m.method call ops h p q).1
      ((result.created u p).length call) (result.index u p call)
      (saved p h x y) rest,fun n => keep (saved p h x y n)⟩

def Collected (xs : Pairs) : Prop :=
  ∀ {S : Type} (call : Calls S) (ops : Strings.Ops S) (f : Arrays.Factory S)
    (h : Heap S) proto p q, ∃ u j t,
    TagOrder.Listed f (h.allocate (table proto (fields xs))).2 h.nodes.length (fields xs) u j ∧
    Checked call ops p q xs u t ∧ Keeps u t

theorem collected (ok : admissible xs = true) : Collected xs := by
  intro S call ops f h proto p q
  obtain ⟨u,j,rows⟩ := TagOrder.entries (good ok).keys (good ok).bound f h proto
  obtain ⟨t,events,saved⟩ := checked call ops p q (Bool.and_eq_true _ _ |>.mp ok).2 u
  exact ⟨u,j,t,rows,events,saved⟩

end JsProof.Objects.Intl.TagBase
