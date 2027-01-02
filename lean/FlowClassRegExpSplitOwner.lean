import FlowClassRegExpSplitSpecies

/-! Resolve the species holder using ordinary Get, which may walk the
    prototype chain. Run the constructor expression before assigning the
    function, preserving both heap allocations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpMatch (Resolved)
open RegExpSplitSite (onHolder)
open SpeciesConstructor (ctorKey)
open RegExpMatch.SpeciesFlow (constructorFunction closure_effect)
open RegExpMatch.AccessFlow (assign assign_effect assigned reads)
open StringMatchIterator (species)

def borrowedOwner (i : ObjectId) : Code ObjectId :=
  (RegExpMatch.AccessFlow.load i ctorKey).bind fun
  | .object fn => (path RegExpMatchReject.speciesKey).bind fun _ => .done fn
  | _ => .blocked "expected object constructor"

theorem borrowed_iff {i h fn t} :
    Runs machine (borrowedOwner i) h fn t ↔
      Resolved h (onHolder i fn false).path ∧ t = h := by
  rw [borrowedOwner,Runs.bind_iff]
  constructor
  · rintro ⟨v,u,get,rest⟩
    have read := reads.mp get
    have eq := RegExpExecReuse.preserved (StringMutation.read_iff.mpr read)
    subst u
    cases v with
    | object j =>
      obtain ⟨_,w,seen,done⟩ := Runs.bind_iff.mp rest
      cases done
      obtain ⟨seen,rfl⟩ := (path_effect ..).run.mp seen
      exact ⟨.cons read (resolves.mp seen),rfl⟩
    | _ => cases rest
  rintro ⟨seen,eq⟩
  subst t
  change Resolved h (⟨i,ctorKey,.object fn⟩ :: RegExpMatchReject.speciesKey) at seen
  cases seen with
  | cons head tail =>
    exact ⟨.object fn,h,reads.mpr head,
      .bind ((path_effect ..).run.mpr ⟨resolves.mpr tail,rfl⟩) .done⟩

def place (i : ObjectId) : Code ObjectId :=
  constructorFunction.bind fun fn =>
    (assign i species (.object fn)).bind fun _ => .done fn

theorem place_iff {i h fn t} :
    Runs machine (place i) h fn t ↔
      ∃ u, RegExpMatch.closure h = (fn,u) ∧
        Objects.Set StringScripts.getter u i species (.object fn) (.object i) 3
          (.normal true,t) := by
  rw [place,Runs.bind_iff]
  constructor
  · rintro ⟨j,u,built,rest⟩
    obtain ⟨_,w,set,done⟩ := Runs.bind_iff.mp rest
    cases done
    exact ⟨u,Option.some.inj (Flow.Linear.runs_iff.mp built),
      assigned.mp ((Flow.Linear.Commands.exact_run (assign_effect ..)).mp set)⟩
  rintro ⟨u,built,set⟩
  exact ⟨fn,u,Flow.Linear.runs_iff.mpr (congrArg some built),
    .bind ((Flow.Linear.Commands.exact_run (assign_effect ..)).mpr (assigned.mpr set)) .done⟩

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
