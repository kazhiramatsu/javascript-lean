import FlowClassSeriesInstall

/-! Readiness and the terminating initialization path agree on both identities and the live heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpClosures (localVar write read_back)
open RegExpResult (Frame start closure)
open RegExpResult.ResultFlow (Build boot heap env field field_effect object object_effect object_iff
  create_iff assign_iff load_effect)
open RegExpArray.ArrayFlow (create create_effect)
open RegExpIterator (functionPrototype)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open StringMatchIterator (builtinExec)
open RegExpExec (lastKey execKey)
variable {h t : World} {c : Context} {p : Program} {plan : Plan}
  {name : String} {pat : RegExpSyntax.Literal} {rule : Rule} {r : Frame}

theorem setup_iff : setup pat name plan = some (c,t) ↔ Ready pat name plan c t := by
  refine ⟨ready,?_⟩
  rintro ⟨h,x,w,created,flags,made,allocated,_,ne,methods,same,stored⟩
  rw [setup,created]
  dsimp only
  rw [prepared_iff.mpr made]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [allocated]
  dsimp only
  rw [ite_eq_right ne]
  have put := assigned.mpr stored
  unfold Context.rx at put
  rw [put]
  rw [←flags,←same,←methods]
  rfl

theorem launch_iff : (∃ x,Runs machine (launch pat name plan) boot c x ∧ x.heap = t) ↔
    Ready pat name plan c t := by
  rw [←setup_iff,←launch_effect]
  constructor
  · rintro ⟨x,run,rfl⟩
    rw [Flow.Linear.runs_iff.mp run]
    rfl
  intro yes
  obtain ⟨⟨_,x⟩,run,eq⟩ := Assign.map_some yes
  cases eq
  exact ⟨x,Flow.Linear.runs_iff.mpr run,rfl⟩

end JsProof.Test262.RegExpSeries.SeriesFlow
