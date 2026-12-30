import ObjectIntlCatalogSort
import ObjectKeyedMethods

/-!
Iteration over the fresh dense string array inserts into a fresh
ECMAScript Set. Every insertion appends a new key. No deletion,
key replacement or numeric canonicalization is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)
open Locales (text)

inductive Adds (reg : Keyed.Registered) (id : ObjectId) :
    Keyed.Table → List Text → Keyed.Table → Prop where
  | done : Adds reg id t [] t
  | step : Keyed.Executes reg .set id t (.store (text x) .undef) ⟨.normal (.object id),t'⟩ →
      Adds reg id t' xs last → Adds reg id t (x::xs) last

theorem size_append (t : Keyed.Table) (x : Value) :
    Keyed.size (t ++ [some ⟨x,x⟩]) = Keyed.size t + 1 := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    cases v <;> rw [List.cons_append,Keyed.size,ih] <;> rfl

theorem appendAll {xs : List Text} (sorted : Sorted xs) (reg : Keyed.Registered)
    (id : ObjectId) (t : Keyed.Table)
    (fresh : ∀ x ∈ xs, Keyed.lookup (text x) t = none) :
    ∃ last, Adds reg id t xs last ∧ Keyed.size last = Keyed.size t + xs.length := by
  induction xs generalizing t with
  | nil => exact ⟨t,.done,rfl⟩
  | cons x xs ih =>
    have ordering := List.pairwise_cons.mp sorted
    let t' := Keyed.write (text x) (text x) t
    have added : Keyed.Executes reg .set id t (.store (text x) .undef)
        ⟨.normal (.object id),t'⟩ := .stored (j:=text x) rfl
    have remain : ∀ y ∈ xs, Keyed.lookup (text y) t' = none := by
      intro y hit
      have diff : text y ≠ text x := by
        intro h
        apply (ordering.1 y hit).2
        cases h
        rfl
      rw [Keyed.lookup_write_other diff]
      exact fresh y (.tail _ hit)
    obtain ⟨last,more,eq⟩ := ih ordering.2 t' remain
    refine ⟨last,.step added more,?_⟩
    rw [eq]
    unfold t'
    rw [Keyed.append_fresh (fresh x (.head _)),size_append,List.length_cons]
    rw [Nat.add_assoc,Nat.add_comm 1]

def SizeCheck (xs : List Text) := ∀ reg id, ∃ t, Adds reg id [] xs t ∧
  Keyed.Executes reg .set id t .size
    ⟨.normal (.primitive (.number (.ofNat xs.length))),t⟩

theorem size_check {xs : List Text} (ok : Sorted xs) : SizeCheck xs := by
  intro reg id
  obtain ⟨t,adds,n⟩ := appendAll ok reg id [] (fun _ _ => rfl)
  change Keyed.size t = 0 + xs.length at n
  rw [Nat.zero_add] at n
  refine ⟨t,adds,(Keyed.run_iff ..).mp ?_⟩
  rw [← n]
  rfl

end JsProof.Objects.Intl.Catalogue
