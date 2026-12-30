import ObjectIntlResolvedDescriptor

/-!
ECMA-402 §9.2.9, independent of the chosen available locales and
the implementation-defined best fit. Given stable canonical forms and
the answer to each singleton query, FilterLocales preserves exactly
the original list if and only if no singleton is filtered out.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SupportedAll
open Values (Text)
open Filter (Choice Match Memory)
open Canonical (Tags output normal)
open ResolvedRequest (Normalize collect)
open Locales (text)

def Positive (m : Match) (c : Choice) (xs : Tags) : Prop :=
  ∀ t ∈ xs, Filter.filter m c.name [t] = [t]

theorem positive_iff (m : Match) (c : Choice) (xs : Tags) :
    Filter.filter m c.name xs = xs ↔ Positive m c xs := by
  induction xs with
  | nil => exact ⟨fun _ _ mem => (by cases mem),fun _ => rfl⟩
  | cons x xs ih =>
    by_cases keep : m c.name x = true
    · have kept : Filter.filter m c.name [x] = [x] := by
        rw [Filter.filter,List.filter_cons,ite_eq_left keep]; rfl
      have expand : Filter.filter m c.name (x::xs) = x::Filter.filter m c.name xs := by
        rw [Filter.filter,List.filter_cons,ite_eq_left keep]; rfl
      rw [expand,List.cons.injEq,and_iff_right rfl,ih]
      constructor
      · intro ok t mem
        cases mem with
        | head => exact kept
        | tail _ sub => exact ok _ sub
      · exact fun ok t mem => ok t (.tail _ mem)
    · constructor
      · intro eq
        rw [Filter.filter,List.filter_cons,ite_eq_right keep] at eq
        have le := Filter.bounded m c.name xs
        unfold Filter.filter at le
        rw [eq,List.length_cons] at le
        exact False.elim (Nat.not_succ_le_self _ le)
      · intro ok
        have eq := ok x (.head _)
        rw [Filter.filter,List.filter_cons,ite_eq_right keep] at eq
        cases eq

structure Data (f : Normalize) (m : Match) (c : Choice) (xs : Tags) : Prop where
  stable : ∀ t ∈ xs, f t = some t
  positive : Positive m c xs

theorem canonicalized {xs : Tags} {f : Normalize} (stable : ∀ t ∈ xs, f t = some t)
    {seen} (unique : (seen ++ xs).Nodup) :
    collect f seen xs = some (seen ++ xs) := by
  induction xs generalizing seen with
  | nil => rw [List.append_nil]; rfl
  | cons x xs ih =>
    have fresh : x ∉ seen := by
      have aux : ∀ ys : Tags, (ys ++ x::xs).Nodup → x ∉ ys := by
        intro ys
        induction ys with
        | nil => intro _ bad; cases bad
        | cons y ys hyp =>
          intro good mem
          obtain ⟨ne,tail⟩ := List.nodup_cons.mp good
          cases mem with
          | head => exact ne (List.mem_append.mpr (.inr (.head _)))
          | tail _ sub => exact hyp tail sub
      exact aux _ unique
    have missing : ¬ Canonical.admitted x seen = true := fun h => fresh (Canonical.admits h)
    rw [collect,stable x (.head _)]
    change collect f (Canonical.add seen x) xs = _
    rw [Canonical.add,ite_eq_right missing]
    have next := ih (fun _ mem => stable _ (.tail _ mem)) (seen:=seen ++ [x]) (by
      rw [List.append_assoc]; exact unique)
    rw [List.append_assoc] at next
    exact next

end JsProof.Objects.Intl.SupportedAll
