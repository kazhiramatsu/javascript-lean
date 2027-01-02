import FlowClassRegExpCellEngine

/-! A call returning no match and a failed or unsupported call are distinct.
    Index assertions use a fresh property read and the harness equality. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCell.CellFlow
open Objects
open Values (Text)
open StringScripts (World)
open StringScripts.StringFlow (fire fires Code)
open StringFlags (Scope Realm)
open RegExpSetSite (Language Literal createRx)
open RegExpSetSite.SiteFlow (Engine Models codePoint codePoint_models evaluate evaluate_iff
  observed_iff createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Flow (Runs)
open Flow.Linear (machine sequence effect effect_of_implements Cell fetch)
variable {α : Type} {m : Language α} {exe : Engine α}

open RegExpArray.ArrayFlow (sample sample_effect saw_iff)

def query (exe : Engine α) (p : α) (i : ObjectId) : Query → Code Unit
  | .test s yes => evaluate exe p i (some (s,yes))
  | .miss s => expectMiss exe p i s
  | .index n => sample i RegExpExec.lastKey (.number (.ofNat n))

theorem query_iff (ok : Models exe m) {p i h q t} :
    Runs machine (query exe p i q) h () t ↔ Inspected m p i h q t := by
  constructor
  · intro called
    cases q with
    | test => exact .test ((evaluate_iff ok).mp called)
    | miss => exact .miss ((miss_iff ok).mp called)
    | index n =>
      obtain ⟨seen,rfl⟩ := (sample_effect ..).run.mp called
      exact .index (saw_iff.mp seen)
  intro seen
  cases seen with
  | test ran => exact (evaluate_iff ok).mpr ran
  | miss ran => exact (miss_iff ok).mpr ran
  | index ran => exact (sample_effect ..).run.mpr ⟨saw_iff.mpr ran,rfl⟩

theorem inspected_iff {p i h q t} : inspect m p i h q = some t ↔ Inspected m p i h q t := by
  refine ⟨inspected,fun seen => ?_⟩
  cases seen with
  | test ran => exact observed_iff.mpr ran
  | index ran => rw [inspect,ite_eq_left (saw_iff.mpr ran)]
  | @miss s _ ran =>
    obtain ⟨lookup,a,u,converted,hit⟩ := ran
    have string : Strings.toText ops.strings h (.primitive (.text s)) = some (.normal a,u) :=
      Strings.coerce_iff.mpr converted
    rw [inspect,miss,ite_eq_left (checked.mpr lookup),string]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [m.checked.mpr hit]
    rfl

theorem query_result (ok : Models exe m) {p i h q t} :
    Runs machine (query exe p i q) h () t ↔ inspect m p i h q = some t :=
  (query_iff ok).trans inspected_iff.symm

end JsProof.Test262.RegExpCell.CellFlow
