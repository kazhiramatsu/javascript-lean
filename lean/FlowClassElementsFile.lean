import FlowClassElementsSample
import FlowSeries
import FlowRun

/-!
One VM runs the declaration, default construction and all comparison
expressions. Each comparison exposes its input and output heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ElementFlow
open Values Objects ClassFlow Elements
open Flow (Runs)
open Flow.Effect (Implements)

variable {h t u : Store} {c : Subject} {xs ys : List Comparison} {p : Elements.Program}

def prepare (c : Subject) : ProgramStep Unit :=
  (Flow.ObjectEffect.require c.checked).bind fun _ =>
  Flow.ObjectEffect.normal (ClassFlow.declaration 1 c.decl) fun _ =>
    (observeStep 1 (.make c.instanceName c.className)).bind fun
      | .created => .done ()
      | _ => .blocked "expected a class instance"

theorem ready : Runs machine (prepare c) Classes.empty () h ↔ c.Ready h := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,valid,tail⟩
    obtain ⟨checked,rfl⟩ := Flow.ObjectEffect.require_iff.mp valid
    obtain ⟨⟨⟩,_,declared,make⟩ := Flow.ObjectEffect.normal_iff.mp tail
    obtain ⟨result,_,observed,last⟩ := Runs.bind_iff.mp make
    cases result <;> cases last
    exact ⟨checked,_,(declaration_iff 1 _).mp declared,(observation_iff 1 _).mp observed⟩
  · rintro ⟨checked,_,declared,created⟩
    exact ⟨(),_,Flow.ObjectEffect.require_iff.mpr ⟨checked,rfl⟩,Flow.ObjectEffect.normal_iff.mpr
      ⟨(),_,(declaration_iff 1 _).mpr declared,Runs.bind_iff.mpr
        ⟨_,_,(observation_iff 1 _).mpr created,.done⟩⟩⟩

def sequence (c : Subject) (xs : List Comparison) : ProgramStep Unit :=
  Flow.Series.compile (compareArray c) xs

theorem sequence_iff :
    Runs machine (sequence c xs) h () t ↔ Elements.Completes c h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [sequence,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .done,fun ok => by cases ok; rfl⟩
  | cons x xs ih =>
    rw [sequence,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .step (compare_array.mp first) (ih.mp rest)
    · intro all
      cases all with
      | step a b => exact ⟨_,compare_array.mpr a,ih.mpr b⟩

def Evaluates (c : Subject) (h : Store) (xs : List Comparison) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (sequence c xs) h) (Flow.VM.start (.done ()) t)

theorem evaluates_iff : Evaluates c h xs t ↔ Elements.Completes c h xs t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem append_iff : Evaluates c h (xs ++ ys) t ↔
    ∃ mid, Evaluates c h xs mid ∧ Evaluates c mid ys t := Flow.Series.trace_append

theorem comparison_at {a : Comparison} (run : Evaluates c h (xs ++ a :: ys) t) :
    ∃ before after, Evaluates c h xs before ∧
      Flow.VM.Trace expand (Flow.VM.start (actual c a.actual) before)
        (Flow.VM.start (.done a.expected) after) ∧ Evaluates c after ys t := by
  obtain ⟨_,_,left,ok,right⟩ := (evaluates_iff.mp run).at_comparison
  exact ⟨_,_,evaluates_iff.mpr left,Flow.VM.execution_iff.mpr
    (actual_iff.mpr ok),evaluates_iff.mpr right⟩

def program (p : Elements.Program) : ProgramStep Unit :=
  (prepare p.subject).bind fun _ => sequence p.subject p.assertions

def Execution (p : Elements.Program) (t : Store) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (program p) Classes.empty) (Flow.VM.start (.done ()) t)

theorem execution_iff : Execution p t ↔
    ∃ mid, p.subject.Ready mid ∧ Elements.Completes p.subject mid p.assertions t := by
  rw [Execution,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,init,rest⟩
    exact ⟨_,ready.mp init,sequence_iff.mp rest⟩
  · rintro ⟨_,init,rest⟩
    exact ⟨(),_,ready.mpr init,sequence_iff.mpr rest⟩

theorem unique (a : Execution p t) (b : Execution p u) : t = u :=
  ((Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)).2

def Success (p : Elements.Program) : Prop := ∃ t, Execution p t

theorem success_iff : Success p ↔ p.success := by
  constructor
  · rintro ⟨final,run⟩
    obtain ⟨first,init,rest⟩ := execution_iff.mp run
    exact ⟨first,final,init,rest⟩
  · rintro ⟨_,_,init,rest⟩
    exact ⟨_,execution_iff.mpr ⟨_,init,rest⟩⟩

theorem checked : p.check = true ↔ Success p := p.check_iff.trans success_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Elements.lexAll strict effective ts ∧
    Elements.parse ts = some p ∧ p.assertions ≠ [] ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ Elements.Pass strict effective := by
  constructor
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mp ok⟩
  · rintro ⟨_,_,lex,parsed,live,ok⟩
    exact ⟨_,_,lex,parsed,live,success_iff.mpr ok⟩

end JsProof.Test262.Classes.ElementFlow
