import Test262IntlLocaleInfoFacts

/-!
Validation quantifies over every data record compatible with
the selected profile. Shape and comparison are data-independent.
Only the two nonempty programs require an additional premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleInfo
open Values Objects


open Intl.Info

theorem pure_data {d : Data} {p : Program} {s : Profile} (plain : s ≠ .nonempty) :
    Assumption d s p := by
  cases s with
  | nonempty => contradiction
  | shape | compare => exact True.intro

private theorem selected (t : Tag) : Selected t := by
  intro S p h; exact constructed _ _ _

private theorem produced {xs} (small : List.length xs ≤ Arrays.maxLength) : Produced xs := by
  intro S p h; exact Intl.Canonical.created _ _ small

private theorem cycles (d : Data) (t : Tag) : Produced (d.hourCycle t) := by
  refine produced (fits ?_ _)
  rw [List.length_map]; exact d.cyclesFit t

private theorem included {xs c} (yes : admits xs c = true) : c.code ∈ xs := by
  induction xs with
  | nil => cases yes
  | cons x xs ih =>
    change (decide (x = c.code) || admits xs c) = true at yes
    rw [Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases yes with rfl|later
    · exact .head _
    · exact .tail _ (ih later)

private theorem positive {α : Type} {xs : List α} (some : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => contradiction
  | cons => exact Nat.succ_pos _

theorem verified {site : Profile} {p : Program} (yes : verify site p = true) : Passed site p := by
  intro d nonempty
  cases p with
  | calendars t => exact ⟨selected t,produced (fits (d.calendarsFit t) _),more _ _⟩
  | cycles t => exact ⟨selected t,cycles d t⟩
  | cycleList t xs =>
    refine ⟨selected t,cycles d t,more _ _,?_⟩
    rw [verify,Bool.and_eq_true,Values.checked_all] at yes
    intro x hit
    obtain ⟨c,rfl⟩ := cycles_only d t x hit
    apply included
    apply yes.2 c
    cases c
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))
  | zones t =>
    cases t <;> try cases yes
    have siteEq : site = .nonempty := of_decide_eq_true yes
    subst site
    exact ⟨selected _,_,rfl,produced (d.zonesFit _),positive nonempty⟩
  | noZones t =>
    refine ⟨selected t,?_⟩
    cases t <;> try rfl
    cases site <;> cases yes
  | sortedZones t =>
    cases t <;> try cases yes
    exact ⟨selected _,_,rfl,produced (d.zonesFit _),fun _ stable => sorted_copy (d.zoneOrder _) stable⟩
  | text t => exact ⟨selected t,fun h p => text_result h p _⟩
  | week t => exact ⟨selected t,fun h p a => week_result h p a _⟩
  | numbering t n =>
    have one : site = .shape ∧ n = 1 := of_decide_eq_true yes
    exact ⟨selected t,produced (xs:=d.numeral t) (by exact (by decide : 1 ≤ Arrays.maxLength)),one.2.symm⟩
  | collations kind tags =>
    cases tags with
    | nil => cases yes
    | cons x xs =>
      refine ⟨(by intro h; cases h),?_⟩
      intro t hit
      refine ⟨selected t,produced (d.collationsFit t),?_⟩
      cases kind with
      | array => exact True.intro
      | sorted => exact fun _ stable => sorted_copy (d.collationOrder t) stable
      | permitted =>
        have siteEq : site = .nonempty := of_decide_eq_true yes
        subst site
        exact ⟨Nat.ne_of_gt (positive (nonempty t hit)),d.noStandard t⟩

end JsProof.Test262.IntlLocaleInfo
