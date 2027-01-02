import FlowClassCollectorLoop
import FlowClassCollectorStep

/-! A checker run refines the same finite path in the relational semantics. Every relational path agrees with any successful checker run, including one with a different budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Flow.PostSchedule (schedule)
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

def loop (bounded : Bool) (q : Loop) (n : Nat) : Code Exit := schedule (stepPlan bounded q) n

theorem loop_effect (q n h) :
    effect (loop true q n) h = PostTest.run (step q) n h := by
  rw [loop,Flow.PostSchedule.scheduled]
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [PostTest.run,step_effect,PostTest.run]
    rcases step q h with _|⟨(_|_),u⟩ <;> try rfl
    exact ih _

theorem ran_iff : (∃ n, Runs machine (loop false q n) h why t) ↔
    PostTest.Ran (Step q) h why t := by
  constructor
  · rintro ⟨_,hit⟩
    exact PostTest.erase ((Flow.PostSchedule.within_iff step_iff).mp hit)
  intro ok
  obtain ⟨n,all⟩ := PostTest.finite ok
  exact ⟨n,(Flow.PostSchedule.within_iff step_iff).mpr (all n (Nat.le_refl _))⟩

theorem bounded (run : Runs machine (loop true q n) h why t) :
    Runs machine (loop false q n) h why t :=
  Flow.PostSchedule.refine_steps checked_step run

theorem consistent {reason m} (hit : Runs machine (loop false q n) h why t)
    (other : PostTest.run (step q) m h = some (reason,u)) : why = reason ∧ t = u :=
  Flow.PostSchedule.unique hit
    (bounded (Flow.Linear.runs_iff.mpr ((loop_effect q m h).trans other)))

end JsProof.Test262.RegExpCollect.CollectionFlow
