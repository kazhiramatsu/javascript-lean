import FlowClassErrorAccess
import FlowClassErrorUnbound
import FlowClassErrorFreeze

/-! One executable plan per program and strictness. A VM witness
    carries the final heap of the original semantics, including all
    side effects before a caught exception. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperErrors.ErrorFlow
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open SuperMethod (Host Name Scope)
open SuperMethod.MethodFlow (Code Answer noCalls no_calls installMethod install_effect
  entry entry_effect layout make)

def compile (strict : Bool) : Program → Code Unit
  | .access host f wanted => checkAccess strict host f wanted
  | .unbound name wanted => inner name wanted
  | .frozen host f => (enter host false strict).bind (freeze f)

theorem compiled (strict p) :
    effect (compile strict p) initial = (p.run strict).map (fun t => ((),t)) := by
  cases p with
  | access host f wanted => exact access_effect ..
  | unbound name wanted => exact inner_effect ..
  | frozen host f =>
    rw [compile,Program.run,sequence,enter_effect]
    cases frame host false strict initial with
    | none => rfl
    | some r =>
      rcases r with ⟨s,h⟩
      exact freeze_effect f s h

def Execution (strict : Bool) (p : Program) (h : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile strict p) initial)
    (Flow.VM.start (.done ()) h)

theorem execution_iff {strict p h} :
    Execution strict p h ↔ Passed strict p h := by
  rw [Execution,Flow.Linear.trace_iff,compiled,← run_iff]
  cases p.run strict with
  | none => exact ⟨(by intro no; cases no),(by intro no; cases no)⟩
  | some t =>
    constructor <;> intro eq <;> cases eq <;> rfl

theorem unique {strict p h t} (a : Execution strict p h) (b : Execution strict p t) :
    h = t := (execution_iff.mp a).unique (execution_iff.mp b)

theorem checked_iff {strict : Bool} {p : Program} :
    p.check strict = true ↔ ∃ h, Execution strict p h := by
  rw [check_iff]
  exact ⟨fun ⟨_,ok⟩ => ⟨_,execution_iff.mpr ok⟩,fun ⟨_,ok⟩ => ⟨_,execution_iff.mp ok⟩⟩

theorem sloppy_iff {p : Program} :
    p.sloppy = true ↔ (∃ h, Execution false p h) ∧ ¬ ∃ h, Execution true p h := by
  rw [Program.sloppy,Bool.and_eq_true,← checked_iff,← checked_iff]
  cases p.check true <;> simp

theorem strict_iff {p : Program} :
    p.strictOnly = true ↔ (∃ h, Execution true p h) ∧ ¬ ∃ h, Execution false p h := by
  rw [Program.strictOnly,Bool.and_eq_true,← checked_iff,← checked_iff]
  cases p.check false <;> simp

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution strict p h

theorem pass_iff {strict effective} : Pass strict effective ↔ SuperErrors.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,tokens,parsed,trace⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mp trace⟩
  · rintro ⟨_,_,_,tokens,parsed,passed⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mpr passed⟩

end JsProof.Test262.SuperErrors.ErrorFlow
