import ObjectIntlDisplayVariantsSchedule

/-!
Lift validation of independent columns to every emitted row. This proof uses no sampling bound and reduces only the four input lists in a concrete certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayVariants
open Values (Text)
open DisplayCode (Valid)

def fields (t : Tables) :=
  t.languages.all (primary ·.word) && t.scripts.all (optScript ·.word) &&
  t.regions.all (optRegion ·.word) && (number 0 t.entries).all (check t.entries)

structure Prepared (p : Tables) : Prop where
  language : ∀ e ∈ p.languages, primary e.word = true
  script : ∀ e ∈ p.scripts, optScript e.word = true
  region : ∀ e ∈ p.regions, optRegion e.word = true
  column : ∀ v ∈ number 0 p.entries, check p.entries v = true

theorem inspected {p} (ok : fields p = true) : Prepared p := by
  rw [fields,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨(Values.checked_all _ _).mp ok.1.1.1,(Values.checked_all _ _).mp ok.1.1.2,
    (Values.checked_all _ _).mp ok.1.2,(Values.checked_all _ _).mp ok.2⟩

theorem expanded {α β : Type} {xs : List α} {f : α → List β} {y : β}
    (mem : y ∈ xs.flatMap f) : ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.flatMap_cons,List.mem_append] at mem
    rcases mem with head|tail
    · exact ⟨x,.head _,head⟩
    · obtain ⟨u,hit,found⟩ := ih tail
      exact ⟨u,.tail _ hit,found⟩

theorem mapped {α β : Type} {xs : List α} {f : α → β} {y : β}
    (mem : y ∈ xs.map f) : ∃ x ∈ xs, y = f x := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.map_cons,List.mem_cons] at mem
    rcases mem with head|tail
    · exact ⟨x,.head _,head⟩
    · obtain ⟨u,hit,found⟩ := ih tail
      exact ⟨u,.tail _ hit,found⟩

theorem Prepared.accepted {p : Tables} (ready : Prepared p) {item} (mem : item ∈ rows p) :
    Strings.allowed item.code = true ∧ Valid .language item.code := by
  obtain ⟨l,le,loop⟩ := expanded mem
  obtain ⟨s,se,loop⟩ := expanded loop
  obtain ⟨r,re,loop⟩ := expanded loop
  obtain ⟨ws,path,rfl⟩ := mapped loop
  obtain ⟨v,ve,hit⟩ := expanded path
  have good := tested (ready.column _ ve) _ hit
  exact valid (base (ready.language _ le) (ready.script _ se) (ready.region _ re)) good

end JsProof.Objects.Intl.DisplayVariants
