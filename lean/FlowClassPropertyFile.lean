import FlowClassObserve
import FlowClassPropertyWrite
import FlowClassPropertyProbe
import FlowSeries

/-!
Class declarations and property observations inhabit a single VM. The
witness of the class profile is the budget passed to its method calls.
Splitting a script preserves the full store, including deletions, the
private slot history and suspended generator identities.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PropertyFlow
open Values Objects WithProperties ClassFlow
open Flow (Plan Runs)


def command (fuel : Nat) : WithProperties.Step → ProgramStep Unit
  | .standard stmt => standard fuel stmt
  | .same left right => same left right
  | .write r v => write r v
  | .probe r => probe r

variable {fuel : Nat} {h t u : Store} {cmd : WithProperties.Step}
  {xs ys : List WithProperties.Step}

theorem command_iff :
    Runs machine (command fuel cmd) h () t ↔ Executes (applyCode fuel) h cmd t := by
  constructor
  · intro run
    cases cmd with
    | standard s =>
      obtain ⟨_,obs,ok⟩ := standard_iff.mp run
      exact .standard obs ok
    | same left right =>
      obtain ⟨rfl,_,a,b⟩ := same_iff.mp run
      exact .same a b
    | write => exact .write (write_iff.mp run)
    | probe => exact .probe (probe_iff.mp run)
  · intro step
    cases step with
    | standard obs ok => exact standard_iff.mpr ⟨_,obs,ok⟩
    | same a b => exact same_iff.mpr ⟨rfl,_,a,b⟩
    | write w => exact write_iff.mpr w
    | probe checked => exact probe_iff.mpr checked

def sequence (fuel : Nat) (xs : List WithProperties.Step) : ProgramStep Unit :=
  Flow.Series.compile (command fuel) xs

theorem sequence_iff :
    Runs machine (sequence fuel xs) h () t ↔
      WithProperties.Completes (applyCode fuel) h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [sequence,Flow.Series.empty]
    exact ⟨fun e => e ▸ .done,fun q => by cases q; rfl⟩
  | cons x xs ih =>
    rw [sequence,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .step (command_iff.mp first) (ih.mp rest)
    · intro all
      cases all with
      | step a b => exact ⟨_,command_iff.mpr a,ih.mpr b⟩

def Evaluates (fuel : Nat) (h : Store) (xs : List WithProperties.Step) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence fuel xs) h) (Flow.VM.start (.done ()) t)

theorem evaluates_iff : Evaluates fuel h xs t ↔
    WithProperties.Completes (applyCode fuel) h xs t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates fuel h (xs ++ ys) t ↔
    ∃ mid, Evaluates fuel h xs mid ∧ Evaluates fuel mid ys t :=
  Flow.Series.trace_append

theorem unique (a : Evaluates fuel h xs t) (b : Evaluates fuel h xs u) : t = u :=
  ((Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)).2

def program (fuel : Nat) (p : Script) : ProgramStep Unit :=
  Flow.ObjectEffect.normal (setup fuel p.classes) (fun _ => sequence fuel p.statements)

def Execution (fuel : Nat) (p : Script) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program fuel p) empty) (Flow.VM.start (.done ()) t)

theorem execution_iff {p : Script} :
    Execution fuel p t ↔ ∃ mid,
      declarations (applyCode fuel) empty p.classes = some (.normal (),mid) ∧
      WithProperties.Completes (applyCode fuel) mid p.statements t := by
  rw [Execution,Flow.VM.execution_iff,program,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨_,_,init,steps⟩
    exact ⟨_,(setup_iff fuel p.classes).mp init,sequence_iff.mp steps⟩
  · rintro ⟨_,init,steps⟩
    exact ⟨(),_,(setup_iff fuel p.classes).mpr init,sequence_iff.mpr steps⟩

def Success (p : Script) (fuel : Nat) : Prop := ∃ t, Execution fuel p t

theorem success_iff {p : Script} : Success p fuel ↔ p.success fuel := by
  constructor
  · rintro ⟨t,exec⟩
    obtain ⟨mid,a,b⟩ := execution_iff.mp exec
    exact ⟨mid,t,a,b⟩
  · rintro ⟨mid,t,a,b⟩
    exact ⟨t,execution_iff.mpr ⟨mid,a,b⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧
    WithProperties.parse ts = some p ∧ p.statements ≠ [] ∧ ∃ n, Success p n

theorem pass_iff {strict effective} :
    Pass strict effective ↔ WithProperties.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,live,_,ok⟩
    exact ⟨_,_,lex,parsed,live,_,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,live,_,ok⟩
    exact ⟨_,_,lex,parsed,live,_,success_iff.mpr ok⟩

end JsProof.Test262.Classes.PropertyFlow
