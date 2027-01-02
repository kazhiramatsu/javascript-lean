import FlowClassRegExpSplitSiteTable

/-! A successful assertion about a thrown constructor still forwards
    the current species marker and the post-call heap to the next row. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitSpecies.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open RegExpMatch.SpeciesFlow (constructorFunction closure_effect)
open RegExpResult.ResultFlow (assign_iff create_iff)
open RegExpArray.ArrayFlow (create)
open RegExpSplitSite (onHolder onReceiver)
open RegExpIterator (functionPrototype)
open SpeciesConstructor (ctorKey)
open Values (Text)

def row (s : Site) (m : Mark) (r : Row) : Code Mark :=
  (changePlan s m r.update).bind fun n =>
    (path s.path).bind fun _ =>
    (Flow.SplitSchedule.invoke (table s n) (s.ops n) (.object s.id) r.arg .undef).bind fun c =>
    (RegExpParts.PartsFlow.observe r.expected c).bind fun _ => .done n

theorem row_iff {s m h r n t} : Runs machine (row s m r) h n t ↔ Step s m h r n t := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,changed,rest⟩
    obtain ⟨_,_,seen,next⟩ := Runs.bind_iff.mp rest
    obtain ⟨yes,rfl⟩ := (path_effect ..).run.mp seen
    obtain ⟨_,_,ran,observe⟩ := Runs.bind_iff.mp next
    obtain ⟨_,_,checked,done⟩ := Runs.bind_iff.mp observe
    cases done
    have hit := (Flow.SplitSchedule.applied (models s n)).mp ran
    exact ⟨_,_,change_iff.mp changed,resolves.mp yes,hit,
      (RegExpParts.PartsFlow.observe_iff rfl hit).mp checked⟩
  rintro ⟨_,⟨_,_⟩,changed,seen,ran,observed⟩
  exact ⟨n,_,change_iff.mpr changed,
    .bind ((path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩)
      (.bind ((Flow.SplitSchedule.applied (models s n)).mpr ran)
        (.bind ((RegExpParts.PartsFlow.observe_iff rfl ran).mpr observed) .done))⟩

def rows (s : Site) : Mark → List Row → Code Mark
  | m,[] => .done m
  | m,r :: rs => (row s m r).bind fun n => rows s n rs

theorem append {s m xs ys h n t} :
    Runs machine (rows s m (xs ++ ys)) h n t ↔
      ∃ k u, Runs machine (rows s m xs) h k u ∧ Runs machine (rows s k ys) u n t := by
  induction xs generalizing m h with
  | nil =>
    refine ⟨fun run => ⟨_,_,.done,run⟩,?_⟩
    rintro ⟨_,_,done,run⟩
    cases done
    exact run
  | cons r rs ih =>
    rw [List.cons_append,rows,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,one,tail⟩
      obtain ⟨_,_,first,last⟩ := ih.mp tail
      exact ⟨_,_,.bind one first,last⟩
    rintro ⟨_,_,first,last⟩
    obtain ⟨_,_,one,rest⟩ := Runs.bind_iff.mp first
    exact ⟨_,_,one,ih.mpr ⟨_,_,rest,last⟩⟩

end JsProof.Test262.RegExpSplitSpecies.SiteFlow
