import FlowClassRegExpSplitPrepare

/-! Resolve the holder before evaluating a replacement. A successful
    property write updates the active constructor marker. An omitted write
    keeps the previous marker, including a constructor that threw. -/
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

def changePlan (s : Site) (m : Mark) : Option Input → Code Mark
  | none => .done m
  | some x => (path s.place.path).bind fun _ =>
    (evaluate x).bind fun (v,n) =>
      (assign s.place.owner s.place.key v).bind fun _ => .done n

theorem change_iff {s m x h n u} :
    Runs machine (changePlan s m x) h n u ↔ Changed s m h x n u := by
  constructor
  · intro ran
    cases x with
    | none => cases ran; exact .idle
    | some =>
      obtain ⟨_,_,seen,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨yes,rfl⟩ := (path_effect ..).run.mp seen
      obtain ⟨⟨_,_⟩,_,rhs,next⟩ := Runs.bind_iff.mp rest
      obtain ⟨_,_,set,done⟩ := Runs.bind_iff.mp next
      cases done
      exact .replace (resolves.mp yes) (evaluate_iff.mp rhs) (assign_iff.mp set)
  intro ready
  cases ready with
  | idle => exact .done
  | replace seen rhs put =>
    exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr seen,rfl⟩)
      (.bind (evaluate_iff.mpr rhs) (.bind (assign_iff.mpr put) .done))

end JsProof.Test262.RegExpSplitSpecies.SiteFlow
