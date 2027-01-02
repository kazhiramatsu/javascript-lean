import FlowClassRegExpGeneratorResult
import FlowClassRegExpUnitSlot
import FlowClassRegExpCompare
import Test262RegExpMatchIterator

/-! Drive the one-unit matcher with the request captured by the
    iterator. Active requests still look up exec dynamically on every turn. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSteps.StepFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpActions (Reply)
open RegExpActions.AdvanceFlow (observe observe_iff)
open Strings.RegExpIteration (Match)
variable {q : RegExpMatchAll.Result} {phase : Phase} {h t : World}
  {i : ObjectId} {r : Reply} {pad : Padding} {x : Match}

def methods (m : RegExpMatchAll.Matcher) :=
  Flow.SingleUnit.install RegExpCursor.CursorFlow.methods ops (slots m)
    StringMatchIterator.builtinExec

theorem models (m) : Flow.PatternProtocol.Models machine (methods m) (dispatch m) :=
  Flow.SingleUnit.installed RegExpCursor.CursorFlow.models (slots m) _

def advance (q : RegExpMatchAll.Result) (phase : Phase) (pad : Padding) : Code Reply :=
  RegExpActions.AdvanceFlow.resume (methods q.matcher) (dispatch q.matcher)
    q.id q.request phase pad

theorem advance_exact :
    Runs machine (advance q phase {}) h r t ↔ next q phase h = some r ∧ t = r.heap :=
  RegExpActions.AdvanceFlow.result_iff (models _) fires

theorem advance_flexible :
    (∃ p, Runs machine (advance q phase p) h r t) ↔ Returned q phase h r ∧ t = r.heap := by
  unfold advance
  rw [RegExpActions.AdvanceFlow.any_result (models _) fires]
  exact ⟨fun ⟨eq,captured,seen⟩ =>
    ⟨⟨IteratorObjects.accepts_iff.mpr rfl,seen,captured⟩,eq⟩,
    fun ⟨hit,eq⟩ => ⟨eq,hit.captured,hit.applied⟩⟩

theorem result (ok : Runs machine (advance q phase pad) h r t) :
    Returned q phase h r ∧ t = r.heap :=
  advance_flexible.mp ⟨pad,ok⟩

theorem suspended (ok : Runs machine (advance q phase pad) h r t)
    (hit : r.result = some i) (once : q.request.global = false) :
    r.phase = .afterSingle := (result ok).1.suspend hit once

end JsProof.Test262.RegExpSteps.StepFlow
