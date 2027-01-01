import FlowAsyncElementsCollect
import FlowAsyncElementsSubject

/-! Synchronous counterpart used by fieldProperties. Its semantic
    predicate uses ordinary [[Get]] even when a narrower executable
    checker declines a getterless access. Both runs are represented. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {h t u : Store}

variable {q : Fields.Program} {events : List Fields.Event}

def PublicFields.program (narrow : Bool) (p : Fields.Program) :=
  (subject p.subject).bind fun env => collect (observe narrow env) p.checks

def PublicFields.Execution (narrow : Bool) (p : Fields.Program)
    (events : List Fields.Event) (t : Store) :=
  Flow.VM.Trace expand (Flow.VM.start (PublicFields.program narrow p) empty)
    (Flow.VM.start (.done events) t)

theorem PublicFields.execution_iff :
    PublicFields.Execution false q events t ↔
      ∃ env h, q.subject.Ready env h ∧ Fields.Completes env h q.checks events t := by
  rw [PublicFields.Execution,Flow.VM.execution_iff,PublicFields.program,Runs.bind_iff]
  exact ⟨fun ⟨_,_,start,tests⟩ => ⟨_,_,subject_iff.mp start,collect_iff.mp tests⟩,
    fun ⟨_,_,start,tests⟩ => ⟨_,_,subject_iff.mpr start,collect_iff.mpr tests⟩⟩

theorem PublicFields.run_iff :
    PublicFields.Execution true q events t ↔ q.run = some (events,t) := by
  rw [PublicFields.Execution,Flow.VM.execution_iff,PublicFields.program,Fields.Program.run]
  have run : At (PublicFields.program true q) empty q.run := by
    unfold PublicFields.program Fields.Program.run
    apply At.chain (subject_exact _)
    intro env s
    exact collect_exact _ _
  exact run

theorem PublicFields.sound (run : PublicFields.Execution true q events t) :
    PublicFields.Execution false q events t := by
  have ok := PublicFields.run_iff.mp run
  rw [Fields.Program.run] at ok
  obtain ⟨⟨env,h⟩,start,tests⟩ := Fields.splitBind ok
  exact PublicFields.execution_iff.mpr ⟨env,h,Fields.Subject.ready start,Fields.completed tests⟩

def PublicFields.Success (p : Fields.Program) : Prop :=
  ∃ events t, PublicFields.Execution false p events t

theorem PublicFields.success_iff : PublicFields.Success q ↔ q.success := by
  constructor
  · rintro ⟨events,t,run⟩
    obtain ⟨env,h,start,tests⟩ := PublicFields.execution_iff.mp run
    exact ⟨env,h,events,t,start,tests⟩
  · rintro ⟨env,h,events,t,start,tests⟩
    exact ⟨_,_,PublicFields.execution_iff.mpr ⟨env,h,start,tests⟩⟩

def PublicFields.Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith Fields.lexAll strict effective ts ∧ Fields.parse ts = some p ∧
    p.checks.any Fields.Check.descriptor = true ∧ PublicFields.Success p

theorem PublicFields.pass_iff {strict : Bool} {raw : String} :
    PublicFields.Pass strict raw ↔ Fields.Pass strict raw :=
  ⟨fun ⟨ts,p,l,r,flag,h⟩ => ⟨ts,p,l,r,flag,PublicFields.success_iff.mp h⟩,
    fun ⟨ts,p,l,r,flag,h⟩ => ⟨ts,p,l,r,flag,PublicFields.success_iff.mpr h⟩⟩

theorem PublicFields.pass {src header body : String} {ts : Fields.Tokens} {p : Fields.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Fields.lexAll body = .ok ts) (parsed : Fields.parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    PublicFields.Pass strict (script strict src) := by
  obtain ⟨⟨events,t⟩,run⟩ := (Fields.is_some p.run).mp ok
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,Fields.parsed_probe parsed,
    events,t,PublicFields.sound (PublicFields.run_iff.mpr run)⟩

end JsProof.Test262.AsyncElementsComposition
