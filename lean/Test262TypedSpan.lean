import Test262TypedSearchNaNRead

/-!
Lightweight interface to compact byte-decoded reads. Keep the same
canonical-key obligations as the typed search and range models, without
importing the complete family of resize and callback interpreters.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedSpan
open Objects Values
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open TypedArrays (Witness)

def Indexed (w : Witness) (le : Bool) (data : DataViews.Bytes) (xs : Column) :=
  ∀ i x, atIndex xs i = some x → ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call ⟨w,le,data⟩ h (Assign.indexKey i) (.object w.id) fuel =
      some (.normal (.primitive x),h)

theorem indexed {w : Witness} {le : Bool} {data : DataViews.Bytes} {xs : Column}
    (size : w.length = some xs.length) (bound : xs.length ≤ 10)
    (read : ∀ i x, atIndex xs i = some x → (Snapshot.mk w le data).value i = .primitive x) :
    Indexed w le data xs := by
  intro i x here S call h fuel
  have short := TypedArrayIndex.in_range.mp ⟨x,here⟩
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le short bound)
  have got := (TypedArrayIndex.present (a:=⟨w,le,data⟩)
    key.canonical (key.valid _ _ size short) h fuel).2.2 call (.object w.id)
  rw [read i x here] at got
  exact got

theorem absent {a : Snapshot} {i : Nat} (small : i < 10)
    (missing : ¬ i < a.record.length.getD 0) : a.descriptor (.ofNat i) = none := by
  apply TypedArrayIndex.absent_iff.mpr
  intro j valid
  obtain ⟨len,bound,inside⟩ := valid.bound
  have asNat := (of_decide_eq_true (TypedSearch.checked i small)).2.1
  have matchIndex := Option.some.inj (asNat.symm.trans (ByteConversions.integer_iff.mpr valid.exact))
  cases matchIndex
  rw [bound] at missing
  exact missing inside

def Every {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x::xs => P x ∧ Every P xs

theorem every {α : Type} {P : α → Prop} {xs : List α} (ok : ∀ x ∈ xs, P x) :
    Every P xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨ok _ (.head _),ih (fun a tail => ok a (.tail _ tail))⟩

end JsProof.Test262.TypedSpan
