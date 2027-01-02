import FlowClassSeriesIndex

/-! Initialize the dynamic counter or the one-shot flag before preparing its captured result. -/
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

def bindLocal (name : String) (v : V) : Build Unit :=
  heap.embed (.read fun h => .write (write h name v) (.done ()))

def initPlan (name : String) : Plan → Build Rule
  | .branches choices =>
    (bindLocal name RegExpQuery.zero).bind fun _ => .done (.branches choices)
  | .once pre fields =>
    (bindLocal name (flag false)).bind fun _ =>
    (makeIndex pre).bind fun idx =>
    (object field fields).bind fun i => .done (.once idx i)

theorem init_effect (name plan h) :
    effect (initPlan name plan) (start h) = prepare name h plan := by
  cases plan with
  | branches => rfl
  | once pre fields =>
    change effect ((makeIndex pre).bind fun idx =>
      (object field fields).bind fun i => .done (Rule.once idx i))
        (start (write h name (flag false))) = _
    rw [sequence,index_effect,prepare]
    generalize index _ _ = slot
    rcases slot with _ | ⟨idx,x⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,object_effect field_effect]
    rcases RegExpResult.literal _ _ _ with _ | ⟨_,_⟩ <;> rfl

theorem prepared_iff : prepare name h plan = some (rule,r) ↔ Initialized name h plan rule r := by
  refine ⟨initialized,?_⟩
  intro ok
  cases ok with
  | branches => rfl
  | once _ idx made =>
    have eq := Flow.Linear.runs_iff.mp ((object_iff field_effect).mpr made)
    rw [object_effect field_effect] at eq
    rw [prepare,index_iff.mpr idx]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [eq]
    rfl

theorem initialized_iff :
    Runs machine (initPlan name plan) (start h) rule r ↔ Initialized name h plan rule r := by
  rw [Flow.Linear.runs_iff,init_effect,prepared_iff]

end JsProof.Test262.RegExpSeries.SeriesFlow
