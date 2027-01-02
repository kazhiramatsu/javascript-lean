import FlowClassCountValue

/-! Observe both identity and count after exec, without changing the post-call state. -/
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

def inspect (i k : ObjectId) (name : String) (x : Row) (out : Objects.Completion V) : Code Unit :=
  ((examine i out x.result).bind fun _ => lastValue i k x.last).bind fun _ =>
    .read fun h => expectTrue (RegExpExecArguments.counted h name x.calls)

theorem check_result (i k name x out h) :
    Confirms h (inspect i k name x out) (observe h i k name x out) := by
  refine ((examine_effect ..).conj (last_check ..)).conj ?_
  rw [Confirms,effect]
  exact Confirms.test ..

theorem result_iff : observe h i k name x out = true ↔ Checked h i k name x out := by
  rw [observe,Bool.and_eq_true,Bool.and_eq_true,observed_iff,check_last,counted_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩⟩

end JsProof.Test262.RegExpCount.CountFlow
