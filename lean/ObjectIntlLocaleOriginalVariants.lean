import ObjectIntlLocaleSlotCreate

/-!
ECMA-402 §6.2.1. When a leading transformation body is entirely a
language followed by variants, the whole body is its longest tlang.
The uniqueness requirement uses the ASCII-lowercase form. Private-use
subtags and repeated Unicode extension keys are never matched here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOriginal
open Values (Text)
open Language (parts language variant fresh)
open LocaleOptions (Variants variants)

theorem fresh_iff {s seen} : fresh s seen = true ↔ s ∉ seen := by
  induction seen with
  | nil => exact ⟨fun _ mem => (by cases mem), fun _ => rfl⟩
  | cons v vs ih =>
    by_cases hit : v = s
    · subst v
      change (!(decide (s = s) || _)) = true ↔ _
      rw [decide_eq_true rfl]
      exact ⟨fun h => (by cases h),fun no => False.elim (no (.head _))⟩
    · have eq : fresh s (v::vs) = fresh s vs := by
        unfold fresh;rw [List.any_cons,decide_eq_false hit,Bool.false_or]
      rw [eq,ih]
      constructor
      · intro no mem
        cases mem with
        | head => exact hit rfl
        | tail _ inRest => exact no inRest
      exact fun no mem => no (.tail _ mem)

theorem distinct {seen xs} (proof : Variants seen xs) :
    xs.Nodup ∧ ∀ s ∈ xs, s ∉ seen := by
  induction proof with
  | endOf => exact ⟨.nil,fun _ bad => by cases bad⟩
  | @next v _ _ _ fit _ ih =>
    rw [fresh_iff] at fit
    refine ⟨List.nodup_cons.mpr ⟨fun h => ih.2 _ h (.head _),ih.1⟩,?_⟩
    intro x member old
    cases member with
    | head => exact fit old
    | tail _ more => exact ih.2 _ more (.tail _ old)

theorem admitted {xs seen} (format : xs.all variant = true)
    (unique : xs.Nodup) (unused : ∀ s ∈ xs, s ∉ seen) : Variants seen xs := by
  induction xs generalizing seen with
  | nil => exact .endOf
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at format
    have old := List.nodup_cons.mp unique
    refine .next format.1 (fresh_iff.mpr (unused _ (.head _))) (ih format.2 old.2 ?_)
    intro s more tail
    rcases List.mem_cons.mp tail with rfl|there
    · exact old.1 more
    exact unused _ (.tail _ more) there

inductive Whole : List Text → List Text → Prop where
  | variants : language l = true → vs.all variant = true → Whole (l::vs) vs

structure Necessary (s : Text) : Prop where
  base : Language.Necessary s
  unique : ∀ xs vs, (parts s).2 = [116]::xs → Whole xs vs → vs.Nodup

def repeated : List Text → Bool
  | [116]::l::xs => language l && xs.all variant && !variants [] xs
  | _ => false

theorem clash {xs} (bad : repeated xs = true) :
    ∃ body vs, xs = [116]::body ∧ Whole body vs ∧ ¬ vs.Nodup := by
  unfold repeated at bad
  split at bad
  · next l vs =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at bad
    refine ⟨_,_,rfl,.variants bad.1.1 bad.1.2,?_⟩
    intro unique
    have all := LocaleOptions.variants_iff.mpr (admitted (seen:=[]) bad.1.2 unique
      (fun _ _ mem => by cases mem))
    rw [bad.2] at all
    cases all
  · cases bad

def reject (s : Text) := Language.rejected s || repeated (parts s).2

theorem excluded {s} (bad : reject s = true) : ¬ Necessary s := by
  intro model
  rw [reject,Bool.or_eq_true] at bad
  rcases bad with failure|failure
  · exact Language.impossible failure model.base
  obtain ⟨body,vs,located,whole,conflict⟩ := clash failure
  exact conflict (model.unique body vs located whole)

end JsProof.Objects.Intl.LocaleOriginal
