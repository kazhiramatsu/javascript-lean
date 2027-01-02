import FlowClassStringPatternLoop

/-! A finite sequence can mix individual observations and loops. Its
    trace agrees with the checker on the exact output heap, and any
    split point exposes the state passed into the second half. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternValues.ValueFlow
open Objects
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPattern (Pattern)
open StringPattern.PatternFlow (call_exact request request_iff)
open RegExpMatch.AccessFlow (load load_effect reads)
open RegExpArray (guardAt)

def command (f : Frame) : Operation → Code Unit
  | .one r => row f 0 r
  | .each p => fetch f.table fun a =>
    (expectTrue (decide (a.size ≤ 64))).bind fun _ => visit f a p a.size 0

theorem command_iff {f op h t} : Flow.Runs machine (command f op) h () t ↔ Step f h op t := by
  constructor
  · intro ran
    cases op with
    | one => exact .one (row_iff.mp ran)
    | each p =>
      rw [command] at ran
      cases table : f.table with
      | none => rw [table] at ran; cases ran
      | some a =>
        rw [table] at ran
        obtain ⟨_,u,test,body⟩ := Flow.Runs.bind_iff.mp ran
        obtain ⟨limit,rfl⟩ := (Confirms.test ..).run.mp test
        exact .each table (of_decide_eq_true limit) ((visit_iff (Nat.zero_add _)).mp body)
  intro seen
  cases seen with
  | one hit => exact row_iff.mpr hit
  | each table size loop =>
    rw [command,table]
    exact .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true size,rfl⟩)
      ((visit_iff (Nat.zero_add _)).mpr loop)

theorem step_exact {f h op t} : step f h op = some t ↔ Step f h op t := by
  refine ⟨stepped,?_⟩
  intro seen
  cases seen with
  | one hit => exact compare_exact.mpr hit
  | each table size iter =>
    rw [step,table]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [decide_eq_true size]
    exact (loop_exact (Nat.zero_add _)).mpr iter

abbrev commands (f : Frame) := Flow.Series.compile (command f)

theorem rows_iff {f ops h t} : Flow.Runs machine (commands f ops) h () t ↔ Runs f h ops t := by
  induction ops generalizing h with
  | nil =>
    constructor
    · intro hit; cases hit; exact .done
    intro seen; cases seen; exact .done
  | cons op ops ih =>
    rw [commands,Flow.Series.cons]
    constructor
    · rintro ⟨u,step,tail⟩
      exact .more (command_iff.mp step) (ih.mp tail)
    intro proof
    cases proof with
    | more entry rest => exact ⟨_,command_iff.mpr entry,ih.mpr rest⟩

theorem run_exact {f h ops t} : run f h ops = some t ↔ Runs f h ops t := by
  refine ⟨runs,?_⟩
  intro proof
  induction proof with
  | done => rfl
  | more entry _ ih => rw [run,step_exact.mpr entry]; exact ih

def Trace (f : Frame) (ops : List Operation) (h t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands f ops) h) (Flow.VM.start (.done ()) t)

theorem trace_exact {f ops h t} : Trace f ops h t ↔ run f h ops = some t :=
  Flow.VM.execution_iff.trans (rows_iff.trans run_exact.symm)

theorem append {f xs ys h t} :
    Trace f (xs ++ ys) h t ↔ ∃ u, Trace f xs h u ∧ Trace f ys u t :=
  Flow.Series.trace_append

end JsProof.Test262.StringPatternValues.ValueFlow
