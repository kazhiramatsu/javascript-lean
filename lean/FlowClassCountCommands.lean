import FlowClassCountStep

/-! Each row allocates a new conversion object. A prefix and suffix share the same literal and exactly the intermediate heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCount.CountFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Values (Datum)
open RegExpCursor (Context initial)
open RegExpCursor.CursorFlow (literalFields record_effect examine examine_effect observed_iff
  member member_iff member_effect)
open RegExpExecArguments.CallFlow (counted_iff)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff create create_effect)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
open RegExpExec (lastKey)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
variable {h t : World} {k i : ObjectId} {x : Row} {p : Program} {c : Context} {name : String}
  {v : Datum} {out : Objects.Completion V} {clear : Bool} {xs ys : List Item}

def row (c : Context) (name : String) (clear : Bool) (a : Item) :=
  (valueOf name a.value).bind fun k => request c name k clear a.row

def History (c : Context) (name : String) (clear : Bool) (h : World) (xs : List Item) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (row c name clear) xs) h)
    (Flow.VM.start (.done ()) t)

theorem history_iff : History c name clear h xs t ↔ Series c name clear h xs t := by
  rw [History,Flow.VM.execution_iff]
  constructor
  · induction xs generalizing h with
    | nil => intro ok; cases Flow.Series.empty.mp ok; exact .nil
    | cons a xs ih =>
      intro ok
      obtain ⟨u,one,tail⟩ := Flow.Series.cons.mp ok
      obtain ⟨_,_,obj,step⟩ := Runs.bind_iff.mp one
      exact .cons (held.mp obj) (fresh (held.mp obj)) (request_iff.mp step) (ih tail)
  intro ok
  induction ok with
  | nil => exact Flow.Series.empty.mpr rfl
  | cons obj _ step _ ih =>
    exact Flow.Series.cons.mpr ⟨_,.bind (held.mpr obj) (request_iff.mpr step),ih⟩

theorem append : History c name clear h (xs ++ ys) t ↔
    ∃ u, History c name clear h xs u ∧ History c name clear u ys t :=
  Flow.Series.trace_append

theorem evaluated : series c name clear h xs = some t ↔ Series c name clear h xs t := by
  refine ⟨series_checked,?_⟩
  intro seen
  induction seen with
  | nil => rfl
  | cons obj _ hit _ ih =>
    rw [series,obj]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [step_iff.mpr hit]
    exact ih

end JsProof.Test262.RegExpCount.CountFlow
