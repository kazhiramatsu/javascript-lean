import FlowClassRegExpSplitHolder

/-! The named holder is allocated before the regexp. With an inline
    constructor assignment these allocations occur in the opposite order. -/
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

def prepare : Source → Code Site
  | .ordinary => (allocate ordinary).bind fun i => .done ⟨i,none,onReceiver i⟩
  | .literal p none =>
    (create p.parsed).bind fun c => .done ⟨c.id,some p,onReceiver c.id⟩
  | .literal p (some false) =>
    (create p.parsed).bind fun c => holder.bind fun fn =>
    (assign c.id ctorKey (.object fn)).bind fun _ =>
      .done ⟨c.id,some p,onHolder c.id fn false⟩
  | .literal p (some true) =>
    holder.bind fun fn => (create p.parsed).bind fun c =>
    (assign c.id ctorKey (.object fn)).bind fun _ =>
      .done ⟨c.id,some p,onHolder c.id fn true⟩

theorem prepare_iff {source s h} :
    Runs machine (prepare source) initial s h ↔ Began source s h := by
  constructor
  · intro ran
    rcases source with _ | ⟨p,_|(_|_)⟩
    · obtain ⟨_,_,fresh,done⟩ := Runs.bind_iff.mp ran
      cases done
      exact .ordinary (Option.some.inj (Flow.Linear.runs_iff.mp fresh))
    · obtain ⟨_,_,rx,done⟩ := Runs.bind_iff.mp ran
      cases done
      exact .literal (create_iff.mp rx)
    · obtain ⟨_,_,rx,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨_,_,fn,next⟩ := Runs.bind_iff.mp rest
      obtain ⟨_,_,set,done⟩ := Runs.bind_iff.mp next
      cases done
      exact .inline (create_iff.mp rx) (holder_iff.mp fn) (assign_iff.mp set)
    · obtain ⟨_,_,fn,rest⟩ := Runs.bind_iff.mp ran
      obtain ⟨_,_,rx,next⟩ := Runs.bind_iff.mp rest
      obtain ⟨_,_,set,done⟩ := Runs.bind_iff.mp next
      cases done
      exact .named (holder_iff.mp fn) (create_iff.mp rx) (assign_iff.mp set)
  intro ready
  cases ready with
  | ordinary fresh => exact .bind (Flow.Linear.runs_iff.mpr (congrArg some fresh)) .done
  | literal rx => exact .bind (create_iff.mpr rx) .done
  | inline rx fn set =>
    exact .bind (create_iff.mpr rx) (.bind (holder_iff.mpr fn) (.bind (assign_iff.mpr set) .done))
  | named fn rx set =>
    exact .bind (holder_iff.mpr fn) (.bind (create_iff.mpr rx) (.bind (assign_iff.mpr set) .done))

end JsProof.Test262.RegExpSplitSpecies.SiteFlow
