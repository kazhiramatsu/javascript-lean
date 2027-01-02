import FlowClassStringPatternTable
import Test262StringPatternMatch

/-! The observation relation leaves initial array allocation open.
    The checked machine additionally enforces the checker bounds and
    constructs the exact array on the intrinsic heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternMatch.MatchFlow
open Objects
open Flow.Linear (machine effect sequence expectTrue Confirms)
open StringScripts.StringFlow (Code)
open StringScripts (World)
open StringPatternValues
open StringPatternValues.ValueFlow (table table_effect commands rows_iff run_exact)
open Values (Text Datum)

def startPlan (s : Text) : Option (List Datum) → Code Frame
  | none => .done ⟨s,none,none⟩
  | some xs => (table xs).bind fun a => .done ⟨s,some a,none⟩

theorem startPlan_iff {s entries f t} :
    Flow.Runs machine (startPlan s entries) StringPattern.initial f t ↔
      prepare s entries = some (f,t) := by
  rw [Flow.Linear.runs_iff]
  cases entries with
  | none => rfl
  | some xs =>
    rw [startPlan,sequence,table_effect,prepare]
    cases literal StringPattern.initial xs <;> rfl

def admissible (p : Program) :=
  StringPattern.charRange p.subject && p.subject.length ≤ 192 && !p.operations.isEmpty

def program (p : Program) : Code Unit :=
  (expectTrue (admissible p)).bind fun _ =>
    (startPlan p.subject p.entries).bind fun f => commands f p.operations

def Trace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) StringPattern.initial)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {p t} : Trace p t ↔ execute p = some t := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff,execute]
  constructor
  · rintro ⟨_,_,check,next⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp check
    obtain ⟨f,h,init,ran⟩ := Flow.Runs.bind_iff.mp next
    unfold admissible at ok
    rw [ok]
    dsimp only [show (guard (true = true) : Option Unit) = some () from rfl,
      Option.bind_eq_bind,Option.bind_some]
    rw [startPlan_iff.mp init]
    exact run_exact.mpr (rows_iff.mp ran)
  intro hit
  obtain ⟨_,yes,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨f,h⟩,pre,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨GeneratorMeta.guarded yes,rfl⟩,
    .bind (startPlan_iff.mpr pre) (rows_iff.mpr (run_exact.mp done))⟩

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  constructor
  · rintro ⟨t,ran⟩
    rw [check,trace_iff.mp ran]
    rfl
  intro hit
  cases eq : execute p with
  | none => rw [check,eq] at hit; cases hit
  | some t => exact ⟨t,trace_iff.mpr eq⟩

def Complete (p : Program) :=
  ∃ f h t, Prepared p.subject p.entries f h ∧ ValueFlow.Trace f p.operations h t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨f,h,t,pre,trace⟩
    exact ⟨f,h,t,pre,rows_iff.mp (Flow.VM.execution_iff.mp trace)⟩
  rintro ⟨f,h,t,pre,ran⟩
  exact ⟨f,h,t,pre,Flow.VM.execution_iff.mpr (rows_iff.mpr ran)⟩

end JsProof.Test262.StringPatternMatch.MatchFlow
