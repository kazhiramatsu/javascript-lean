import FlowClassScriptCellUpdate
import FlowClassRegExpInspect
import FlowClassRegExpContextCall
import Test262RegExpCaptureReset

/-! Reserve the three Script cells in declaration order. A later write uses
    OrdinarySet on the actual global receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCaptureReset.ResetFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine Confirms expectTrue)
open Flow.Linear.Commands (receipt)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires allocate)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (path path_effect check_effect)
open RegExpUnit (indexKey inputKey)
open RegExpArray.ArrayFlow (sample sample_effect compareAt compare_effect loopAt loop_effect)

theorem receipt_of_runs {S : Type} {x : Flow.Linear.Code S Unit} {h : S} {r : Option S}
    (ok : ∀ {t}, Runs machine x h () t ↔ r = some t) :
    effect x h = r.map receipt := by
  cases eq : r with
  | none =>
    cases observed : effect x h with
    | none => rfl
    | some a =>
      obtain ⟨⟨⟩,u⟩ := a
      have hit := ok.mp (Flow.Linear.runs_iff.mpr observed)
      rw [eq] at hit
      cases hit
  | some t => exact Flow.Linear.runs_iff.mp (ok.mpr eq)

def reserve (name : String) : Code Unit := Flow.ScriptCell.reserve globalId (key name)

def place (name : String) (v : V) : Code Unit :=
  Flow.ScriptCell.install fire globalId (key name) v

theorem place_effect (name v h) :
    effect (place name v) h = (GlobalVar.place globalId h (key name) v).map receipt :=
  receipt_of_runs (Flow.ScriptCell.installed fires)

def cells (p : Program) : Code Unit :=
  (reserve p.regexp).bind fun _ => (reserve p.input).bind fun _ => reserve p.result

theorem cells_effect (p) : effect (cells p) RegExpContext.initial = (declare p).map receipt := by
  rw [cells,declare]
  apply Flow.Linear.Framed.then_heap (receipt_of_runs Flow.ScriptCell.reserve_iff)
  intro h
  apply Flow.Linear.Framed.then_heap (receipt_of_runs Flow.ScriptCell.reserve_iff)
  intro t
  exact receipt_of_runs Flow.ScriptCell.reserve_iff

end JsProof.Test262.RegExpCaptureReset.ResetFlow
