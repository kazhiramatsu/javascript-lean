import FlowClassYieldNames
import FlowClassYieldAppend

/-!
Start with the original global environment. A single run generates the
driver replies and all computed-name effects. Erasing the suspensions
gives the ordinary computed program with the identical final state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.YieldFlow
open Values Objects YieldKeys
open WithComputed (State Stage Item Assertion Subject)
open ComputedFlow (Queue ScriptStep)
open Flow (Runs)

variable {p : YieldKeys.Program} {out other : Outputs} {t u : State}

def program (p : YieldKeys.Program) : Task Outputs :=
  (lifted (ComputedFlow.create p.source.subject)).bind fun q =>
  naming p.source.subject p.source.statements q p.source.items p.yielded

def Execution (p : YieldKeys.Program) (out : Outputs) (t : State) :=
  Evaluates (program p) (ComputedFlow.initial p.source.global) out t

theorem execution_iff (valid : p.valid = true) :
    Execution p out t ↔ out = replies p.yielded ∧
      ∃ initial, WithComputed.start p.source.global p.source.subject = some initial ∧
        Driver p.source.subject p.source.statements (.naming initial p.source.items)
          (replies p.yielded) t := by
  rw [Execution,Evaluates,Flow.VM.execution_iff,program,lifted_bind]
  rw [YieldKeys.Program.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
  have keys := valid.1.1.2
  constructor
  · rintro ⟨_,_,created,rest⟩
    obtain ⟨eq,ran⟩ := (naming_iff keys).mp rest
    exact ⟨eq,_,ComputedFlow.create_iff.mp created,ran⟩
  · rintro ⟨eq,initial,start,ran⟩
    exact ⟨Queue.ofStage initial,ComputedFlow.world initial,ComputedFlow.create_iff.mpr start,
      (naming_iff keys).mpr ⟨eq,ran⟩⟩

theorem erase (valid : p.valid = true) (ran : Execution p out t) :
    ComputedFlow.Execution p.source t := by
  obtain ⟨_,initial,created,driver⟩ := (execution_iff valid).mp ran
  obtain ⟨_,_,mid,installed,built,checked⟩ := resume_names driver
  exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨(),mid,Runs.bind_iff.mpr ⟨Queue.ofStage initial,ComputedFlow.world initial,
      ComputedFlow.create_iff.mpr created,Runs.bind_iff.mpr
        ⟨_,_,installed,built⟩⟩,checked⟩)

theorem count (valid : p.valid = true) (ran : Execution p out t) :
    out.length = p.source.items.length + p.source.statements.length + 1 := by
  obtain ⟨rfl,_,_,driver⟩ := (execution_iff valid).mp ran
  exact driver.length

theorem unique (first : Execution p out t) (second : Execution p other u) :
    out = other ∧ t = u :=
  (Flow.VM.execution_iff.mp first).deterministic (Flow.VM.execution_iff.mp second)

def Success (p : YieldKeys.Program) : Prop :=
  p.valid = true ∧ ∃ output final, Execution p output final

theorem success_iff : Success p ↔ p.Passed := by
  constructor
  · rintro ⟨valid,out,t,ran⟩
    obtain ⟨_,initial,created,driver⟩ := (execution_iff valid).mp ran
    exact ⟨valid,ComputedFlow.success_iff.mp ⟨t,erase valid ran⟩,initial,t,created,driver⟩
  · rintro ⟨valid,_,initial,t,created,driver⟩
    exact ⟨valid,replies p.yielded,t,(execution_iff valid).mpr ⟨rfl,initial,created,driver⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts, ∃ p : YieldKeys.Program, ∃ body tokens, LexedWith YieldKeys.lexAll strict effective ts ∧
    Read.body ts = some body ∧ Read.Lowered [] body tokens p.yielded ∧
    WithComputed.parse tokens = some p.source ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ YieldKeys.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,_,lex,body,lowered,parsed,ok⟩
    exact ⟨_,_,_,_,lex,body,lowered,parsed,success_iff.mp ok⟩
  · rintro ⟨_,_,_,_,lex,body,lowered,parsed,ok⟩
    exact ⟨_,_,_,_,lex,body,lowered,parsed,success_iff.mpr ok⟩

end JsProof.Test262.Classes.YieldFlow
