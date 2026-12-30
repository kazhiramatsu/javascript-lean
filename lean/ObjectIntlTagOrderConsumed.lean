import ObjectIntlTagOrderExtensions
import ObjectIntlCanonicalList

/-!
Successful sections consume each non-private block once. Private-use
material remains an exact suffix after the ASCII case fold, even if it
contains u, t or a singleton that also appears outside private use.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open Options (ascii)

theorem guarded {p : Prop} [Decidable p] {k : Unit → Option α} {r}
    (ok : (guard p : Option Unit).bind k = some r) : p ∧ k () = some r := by
  by_cases holds : p
  · rw [show guard p = some () from ite_eq_left holds] at ok
    exact ⟨holds,ok⟩
  · rw [show guard p = (none : Option Unit) from ite_eq_right holds] at ok
    cases ok

theorem grouped {rules n xs r} (ok : sections rules n xs = some r) : Sections rules xs r := by
  induction n generalizing xs r with
  | zero => cases xs <;> cases ok; exact .nil
  | succ n ih =>
    cases xs with
    | nil => cases ok;exact .nil
    | cons k ks =>
      rw [sections] at ok
      split at ok
      next priv =>
        subst k
        obtain ⟨⟨one,many⟩,eq⟩ := guarded ok
        cases eq
        exact .opaque one many
      next =>
        obtain ⟨nonempty,rest⟩ := guarded ok
        obtain ⟨changed,applied,more⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨after,tree,last⟩ := Assign.bind_some_iff.mp more
        obtain ⟨unused,eq⟩ := guarded last
        cases eq
        refine .more (separated ..) nonempty (blocked applied) (ih tree) ?_
        intro mem
        rw [Canonical.admits_iff.mpr mem] at unused
        cases unused

theorem Sections.unique {rules xs r} (proof : Sections rules xs r) :
    (r.blocks.map Keyword.name).Nodup := by
  induction proof with
  | nil | «opaque» => exact .nil
  | more _ _ _ _ fresh history => exact List.nodup_cons.mpr ⟨fresh,history⟩

theorem Sections.privateLast {rules xs r} (proof : Sections rules xs r) :
    ∃ initial, initial ++ r.privateUse = xs := by
  induction proof with
  | nil => exact ⟨[],rfl⟩
  | «opaque» => exact ⟨[],rfl⟩
  | @more ks raw tail k changed after parsed _ _ _ _ ih =>
    obtain ⟨seen,eq⟩ := ih
    refine ⟨k :: (raw ++ seen),?_⟩
    dsimp only
    rw [List.cons_append,List.append_assoc,eq,parsed.join]

def extensions (rules : Rules) (xs : Parts) :=
  (sections rules xs.length xs).map Rest.render

structure Extended (rules : Rules) (xs result : Parts) : Prop where
  steps : ∃ r, Sections rules xs r ∧
    (r.blocks.map Keyword.name).Nodup ∧
    Normal Keyword.name r.blocks (sort Keyword.name r.blocks) ∧
    (∃ initial, initial ++ r.privateUse = xs) ∧
    result = (sort Keyword.name r.blocks).flatMap Keyword.words ++ r.privateUse

theorem extended {rules xs result} (ok : extensions rules xs = some result) :
    Extended rules xs result := by
  rw [extensions] at ok
  cases eq : sections rules xs.length xs with
  | none => rw [eq] at ok;cases ok
  | some r =>
    rw [eq] at ok;cases ok
    have blocks := grouped eq
    exact ⟨r,blocks,blocks.unique,normal ..,blocks.privateLast,rfl⟩

end JsProof.Objects.Intl.TagOrder
