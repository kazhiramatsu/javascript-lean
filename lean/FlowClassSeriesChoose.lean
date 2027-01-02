import FlowClassSeriesContext
import FlowClassRegExpClosureTerm

/-! Search in source order. Only a successful branch allocates a new result object. -/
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

open RegExpCursor.CursorFlow (literalFields record_effect)

def select (d : Datum) : Branches → Code (Option Fields)
  | [] => .done none
  | (n,fs) :: rest =>
    if Harness.strict d (.number (.ofNat n)) then .done (some fs) else select d rest

theorem selection (d xs h) : effect (select d xs) h = some (choose d xs,h) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨n,fs⟩ := pair
    rw [select,choose]
    cases Harness.strict d (.number (.ofNat n)) with
    | true => rfl
    | false => exact ih

theorem chosen_iff {d xs cut} : Runs machine (select d xs) h cut t ↔
    Chosen d xs cut ∧ t = h := by
  rw [Flow.Linear.runs_iff,selection,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨chosen ..,rfl⟩
  rintro ⟨ok,rfl⟩
  refine ⟨?_,rfl⟩
  induction ok with
  | absent => rfl
  | hit yes => rw [choose,ite_eq_left yes]
  | miss no _ ih => rw [choose,no]; exact ih

def respond : Option Fields → OutcomeCode V
  | none => .done (.normal (.primitive .null))
  | some fs => (literalFields (data fs)).bind fun i => .done (.normal (.object i))

theorem respond_effect (cut h) : effect (respond cut) h = answer cut h := by
  cases cut with
  | none => rfl
  | some fs =>
    rw [respond,sequence,record_effect,answer]
    rcases RegExpMatch.fields _ _ with _|⟨_,_⟩ <;> rfl

theorem answer_iff {cut out} : answer cut h = some out ↔ Answered h cut out := by
  refine ⟨answered,?_⟩
  intro ok
  cases ok with
  | absent => rfl
  | fresh hit _ => rw [answer,hit];rfl

end JsProof.Test262.RegExpSeries.SeriesFlow
