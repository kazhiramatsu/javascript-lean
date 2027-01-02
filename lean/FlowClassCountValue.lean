import FlowClassRegExpCursorFile
import FlowClassExecMonitor
import Test262RegExpCount

/-! A new valueOf closure captures the particular argument of this iteration. -/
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

def valueOf (name : String) (d : Datum) :=
  literalFields [(Conversion.valueOfKey,.method (body name d))]

theorem held : Runs machine (valueOf name v) h i t ↔ hold h name v = some (i,t) := by
  rw [Flow.Linear.runs_iff,valueOf,record_effect,hold]

theorem counted {answer} (ok : Runs machine (StringScripts.StringFlow.body (body name v)) h answer t) :
    answer = .normal (.primitive v) ∧ t.nodes = h.nodes ∧ t.extra.ticks = name :: h.extra.ticks := by
  rw [Flow.Linear.runs_iff,StringScripts.StringFlow.body_effect] at ok
  exact counted_body ok

def lastValue (i k : ObjectId) : Last → Code Unit
  | .identity => RegExpMatch.AccessFlow.check ⟨i,lastKey,.object k⟩
  | .offset d => sample i lastKey d

theorem last_check (i k x h) : Confirms h (lastValue i k x) (checkLast h i k x) := by
  cases x with
  | identity => exact check_effect ..
  | offset => exact sample_effect ..

theorem check_last {last} : checkLast h i k last = true ↔ LastSeen h i k last := by
  cases last with
  | identity => exact RegExpMatch.AccessFlow.checked (x := ⟨i,lastKey,.object k⟩)
  | offset => exact saw_iff

end JsProof.Test262.RegExpCount.CountFlow
