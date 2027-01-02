import FlowClassRegExpSplitField

/-! Exec may return an alias, fresh record or fresh array. All variants
    preserve their exact returned identity. An exception allocates the
    error instead of a result. -/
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

def leave : Exit → OutcomeCode V
  | .raise => raise
  | .value e => (value e).bind fun v => .done (.normal v)
  | .record fs => (record fs).bind fun i => .done (.normal (.object i))
  | .array items => fetch (array items) fun o =>
    (allocate o).bind fun i => .done (.normal (.object i))

theorem leave_effect (e h) : effect (leave e) h = finish h e := by
  cases e with
  | raise => rfl
  | value e =>
    rw [leave,sequence,value_effect,finish]
    cases evaluate h e <;> rfl
  | record fs =>
    rw [leave,sequence,record_effect,finish]
    cases RegExpResult.literal field (RegExpResult.start h) fs <;> rfl
  | array items =>
    rw [leave,finish]
    cases array items <;> rfl

theorem leave_iff {e h out t} :
    Runs machine (leave e) h out t ↔ Finished h e (out,t) := by
  constructor
  · rw [Flow.Linear.runs_iff,leave_effect]
    exact finished
  intro done
  cases done with
  | raise => rw [Flow.Linear.runs_iff]; rfl
  | value hit => exact .bind (value_iff.mpr hit) .done
  | record lit => exact .bind (record_iff.mpr ⟨_,lit,rfl⟩) .done
  | array made allocated _ =>
    rw [leave,made]
    exact .bind (Flow.Linear.runs_iff.mpr (congrArg some allocated)) .done

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
