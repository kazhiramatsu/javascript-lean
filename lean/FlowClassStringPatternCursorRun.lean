import FlowClassStringPatternCursorBody

/-! The executable route has both the canonical array allocation and
    the actual cursor bound. It agrees with the checker on the entire
    post-state, including the final lastIndex observation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternCursor.CursorFlow
open Objects
open Values (Text Number)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringPatternValues (Table Read last)
open StringPatternValues.ValueFlow (last_iff table table_iff read_exact commands rows_iff run_exact)
open RegExpExec (lastKey)
open RegExpMatch.AccessFlow (assign assign_effect assigned)

def program (p : Program) : Code Unit :=
  (expectTrue (allowed p)).bind fun _ =>
    (StringPatternValues.ValueFlow.table p.entries).bind (trial true p)

def Trace (p : Program) (out : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) initial)
    (Flow.VM.start (.done ()) out)

theorem trace_iff {p out} : Trace p out ↔ execute p = some out := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff,execute]
  constructor
  · rintro ⟨_,_,check,rest⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp check
    obtain ⟨a,h,start,trial⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨r,t,n,u,made,write,fit,before,run,after⟩ := trial_iff.mp trial
    have set := update_exact.mp (update_iff.mpr ⟨write,fit⟩)
    rw [ok]
    dsimp only [show (guard (true = true) : Option Unit) = some () from rfl,
      Option.bind_eq_bind,Option.bind_some]
    rw [table_iff.mp start]
    dsimp only [Option.bind_some]
    rw [made.ran]
    dsimp only
    rw [set]
    dsimp only [Option.bind_some]
    rw [observe_iff.mpr before]
    rw [run_exact.mpr run]
    dsimp only [Option.bind_some]
    rw [observe_iff.mpr after]
    rfl
  intro hit
  obtain ⟨_,inside,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨a,h⟩,arr,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨n,u⟩,start,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,done,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,after,finalStep⟩ := Assign.bind_some_iff.mp rest
  cases finalStep
  obtain ⟨write,fit⟩ := update_iff.mp (update_exact.mpr start)
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨GeneratorMeta.guarded inside,rfl⟩,
    .bind (table_iff.mpr arr) (trial_iff.mpr ⟨_,_,n,u,StringPattern.created p.regexp h,write,fit,
      observed (GeneratorMeta.guarded before),run_exact.mp done,observed (GeneratorMeta.guarded after)⟩)⟩

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,ran⟩
    rw [check,trace_iff.mp ran]
    rfl
  intro hit
  cases eq : execute p with
  | none => rw [check,eq] at hit; cases hit
  | some t => exact ⟨t,trace_iff.mpr eq⟩

end JsProof.Test262.StringPatternCursor.CursorFlow
