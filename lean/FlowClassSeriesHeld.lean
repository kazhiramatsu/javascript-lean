import FlowClassSeriesCounter

/-! One-shot branch. Assign lastIndex before setting the completed bit and retain the captured result identity. -/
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

def updateCursor (rx : ObjectId) : Option ObjectId → Code Unit
  | none => .done ()
  | some i => assign rx lastKey (.object i)

theorem update_effect (rx pre h) : effect (updateCursor rx pre) h =
    (update rx h pre).map Flow.Linear.Commands.receipt := by
  cases pre with
  | none => rfl
  | some i => exact assign_effect rx lastKey (.object i) h

def held (rx : ObjectId) (name : String) (i : ObjectId) (pre : Option ObjectId) :
    OutcomeCode V := .read fun h =>
  match localVar h name with
  | some (.primitive (.flag true)) => .done (.normal (.primitive .null))
  | some (.primitive (.flag false)) =>
    (updateCursor rx pre).bind fun _ =>
    .read fun t => .write (write t name (flag true)) (.done (.normal (.object i)))
  | _ => .blocked "missing or non-boolean one-shot flag"

theorem held_effect (rx name i pre h) : effect (held rx name i pre) h = once rx name i pre h := by
  rw [held,effect,once]
  rcases localVar h name with _|((_|_|b|_|_|_)|_|_) <;> try rfl
  cases b <;> try rfl
  rw [sequence,update_effect]
  cases update rx h pre <;> rfl

theorem held_iff {rx i pre out} :
    Runs machine (held rx name i pre) h out t ↔ Replied rx name i pre h (out,t) := by
  rw [Flow.Linear.runs_iff,held_effect]
  refine ⟨replied,?_⟩
  intro ok
  cases ok with
  | finished same => rw [once,same];rfl
  | @first u same hit _ =>
    have changed : update rx h pre = some u := by
      cases pre with
      | none => exact congrArg some hit
      | some i => exact assigned.mpr hit
    rw [once,same]
    change (do let t ← update rx h pre
               return (Objects.Completion.normal (Objects.Value.object i),write t name (flag true))) = _
    rw [changed];rfl

end JsProof.Test262.RegExpSeries.SeriesFlow
