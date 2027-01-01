import FlowClassComputedPrepare
import FlowClassComputedObserve
import FlowSeries

/-!
The complete file starts from its declared global and an empty heap.
Preparation, any before-write, and each assertion execute in that same
machine. The final state is preserved in both directions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)
open ClassFlow (Dispatch Reply ProgramStep)

def assertion (a : Assertion) : ScriptStep Unit :=
  (sample a).bind fun v =>
    if Harness.accepts (some true) v a.expected.datum then .done ()
    else .blocked "computed assertion failed"

variable {s t u : State} {a : Assertion} {xs ys : List Assertion} {p : WithComputed.Program}

theorem assertion_iff :
    Runs machine (assertion a) s () t ↔
      ∃ v, WithComputed.sample s a = some (v,t) ∧
        Harness.Returns (some true) v a.expected.datum := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨v,z,run,last⟩
    split at last
    · rename_i ok
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp last
      exact ⟨_,sample_iff.mp run,(Harness.accepts_iff ..).mp ok⟩
    · cases last
  · rintro ⟨v,run,ok⟩
    refine ⟨v,t,sample_iff.mpr run,?_⟩
    rw [ite_eq_left ((Harness.accepts_iff ..).mpr ok)]
    exact .done

def sequence (xs : List Assertion) : ScriptStep Unit := Flow.Series.compile assertion xs

theorem sequence_iff :
    Runs machine (sequence xs) s () t ↔ WithComputed.Completes s xs t := by
  induction xs generalizing s with
  | nil =>
    rw [sequence,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .done,fun c => by cases c; rfl⟩
  | cons a rest ih =>
    rw [sequence,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨_,observed,passed⟩ := assertion_iff.mp one
      exact .step observed passed (ih.mp tail)
    · intro all
      cases all with
      | step obs pass tail => exact ⟨_,assertion_iff.mpr ⟨_,obs,pass⟩,ih.mpr tail⟩

def Evaluates (s : State) (xs : List Assertion) (t : State) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence xs) s) (Flow.VM.start (.done ()) t)

theorem evaluates_iff : Evaluates s xs t ↔ WithComputed.Completes s xs t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates s (xs ++ ys) t ↔
    ∃ mid, Evaluates s xs mid ∧ Evaluates mid ys t :=
  Flow.Series.trace_append

theorem unique (a : Evaluates s xs t) (b : Evaluates s xs u) : t = u :=
  ((Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)).2

def program (p : WithComputed.Program) : ScriptStep Unit :=
  (prepare p).bind fun _ => sequence p.statements

def Execution (p : WithComputed.Program) (t : State) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program p) (initial p.global)) (Flow.VM.start (.done ()) t)

theorem execution_iff : Execution p t ↔
    ∃ mid, Prepared p mid ∧ WithComputed.Completes mid p.statements t := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  exact ⟨fun ⟨_,_,init,all⟩ => ⟨_,prepare_iff.mp init,sequence_iff.mp all⟩,
    fun ⟨_,init,all⟩ => ⟨(),_,prepare_iff.mpr init,sequence_iff.mpr all⟩⟩

theorem run_iff : Execution p t ↔ p.run = some t := by
  rw [execution_iff,WithComputed.Program.run]
  constructor
  · rintro ⟨_,ready,steps⟩
    rw [WithComputed.prepared_iff.mpr ready]
    exact WithComputed.steps_iff.mpr steps
  · cases h : p.prepare with
    | none => intro bad; cases bad
    | some mid =>
      exact fun ok => ⟨mid,WithComputed.prepared_iff.mp h,WithComputed.steps_iff.mp ok⟩

def Success (p : WithComputed.Program) : Prop := ∃ t, Execution p t

theorem success_iff : Success p ↔ p.success := by
  constructor
  · rintro ⟨t,exec⟩
    obtain ⟨mid,a,b⟩ := execution_iff.mp exec
    exact ⟨mid,t,a,b⟩
  · rintro ⟨mid,t,a,b⟩
    exact ⟨t,execution_iff.mpr ⟨mid,a,b⟩⟩

theorem check_iff : p.check = true ↔ Success p :=
  p.check_iff.trans success_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith WithComputed.lexAll strict effective ts ∧ WithComputed.parse ts = some p ∧
    p.statements ≠ [] ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ WithComputed.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mpr ok⟩

end JsProof.Test262.Classes.ComputedFlow
