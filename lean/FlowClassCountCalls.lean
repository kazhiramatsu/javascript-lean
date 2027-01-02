import FlowClassCountCommands

/-! A named holder is created before the literal. Inline holders and repeated reset calls are created afterward. -/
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

def program (name : String) (lit : RegExpSyntax.Literal) : Calls → Code Unit
  | .named a =>
    (resetPlan name true).bind fun _ =>
    (valueOf name a.value).bind fun k =>
    (create lit).bind fun c => request c name k false a.row
  | .inlineObject a =>
    (resetPlan name true).bind fun _ =>
    (create lit).bind fun c => Flow.Series.compile (row c name false) [a]
  | .resets xs => (create lit).bind fun c => Flow.Series.compile (row c name true) xs

theorem after_reset {x : Code Unit} :
    Runs machine ((resetPlan name true).bind fun _ => x) h () t ↔
    Runs machine x (reset h name) () t := by
  rw [Flow.Linear.runs_iff,sequence,Flow.Linear.runs_iff];rfl

theorem after_create {lit} {f : Context → Code Unit} :
    Runs machine ((create lit).bind f) h () t ↔
    let (c,u) := RegExpCursor.create lit h
    Runs machine (f c) u () t := by
  rw [Flow.Linear.runs_iff,sequence,create_effect]
  cases RegExpCursor.create lit h
  exact Flow.Linear.runs_iff.symm

theorem call_iff {lit calls} :
    Runs machine (program name lit calls) initial () t ↔ Finished name lit calls t := by
  cases calls with
  | named a =>
    rw [program,after_reset,Runs.bind_iff,Finished]
    constructor
    · rintro ⟨k,u,made,rest⟩
      refine ⟨k,u,held.mp made,fresh (held.mp made),?_⟩
      rw [after_create] at rest
      cases eq : RegExpCursor.create lit u
      rw [eq] at rest
      exact request_iff.mp rest
    rintro ⟨k,u,made,_,rest⟩
    refine ⟨k,u,held.mpr made,after_create.mpr ?_⟩
    cases eq : RegExpCursor.create lit u
    rw [eq] at rest
    exact request_iff.mpr rest
  | inlineObject a =>
    rw [program,after_reset,after_create,Finished]
    cases RegExpCursor.create lit (reset initial name)
    exact Flow.VM.execution_iff.symm.trans history_iff
  | resets xs =>
    rw [program,after_create,Finished]
    cases RegExpCursor.create lit initial
    exact Flow.VM.execution_iff.symm.trans history_iff

end JsProof.Test262.RegExpCount.CountFlow
