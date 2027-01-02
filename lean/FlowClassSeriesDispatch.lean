import FlowClassSeriesHeld

/-! Validate the matcher identity, receiver and single subject argument before entering either callback path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries.SeriesFlow
open Objects
open RegExpProtocol.ProtocolFlow (matcher matcher_models observe_iff)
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

def action (c : Context) : OutcomeCode V :=
  match c.rule with
  | .branches xs => count c.name xs
  | .once pre i => held c.rx c.name i pre

theorem action_effect (c h) : effect (action c) h = execute c h := by
  delta action execute
  cases c.rule with
  | branches xs => exact count_effect c.name xs h
  | once pre i => exact held_effect c.rx c.name i pre h

theorem action_iff {out} :
    Runs machine (action c) h out t ↔ Executed c h (out,t) := by
  delta action Executed
  cases c.rule with
  | branches => exact count_iff
  | once => exact held_iff

def request (c : Context) (self : V) : List V → OutcomeCode V
  | [.primitive (.text _)] =>
    if self = .object c.rx then action c else .blocked "different exec receiver"
  | _ => .blocked "different exec arguments"

def dispatch (c : Context) (fn self : V) (args : List V) : OutcomeCode V :=
  if fn = .object c.fn then request c self args
  else (matcher (some c.source) c.methods).conversion.call fn self args

theorem dispatch_iff (c fn self args) : Flow.Effect.Implements machine
    (dispatch c fn self args) (fun h => call c h fn self args) := by
  intro h out t
  dsimp only [dispatch,call]
  by_cases own : fn = .object c.fn
  · rw [ite_eq_left own,ite_eq_left own,Flow.Linear.runs_iff]
    rcases args with _|⟨(_|_|_),(_|_)⟩ <;> try rfl
    all_goals cases ‹Datum› <;> try rfl
    dsimp only [request]
    by_cases yes : self = .object c.rx
    · rw [ite_eq_left yes,ite_eq_left yes,action_effect]
    rw [ite_eq_right yes,ite_eq_right yes]
    rfl
  rw [ite_eq_right own,ite_eq_right own]
  exact (matcher_models (some c.source) c.methods).conversion.call fn self args

end JsProof.Test262.RegExpSeries.SeriesFlow
