import FlowAsyncElementsPrivateList

/-! Synchronous private-generator profiles. Preserve the helper
    requirement and the invocation check for both script variants. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.PrivateGenerator (World)
variable {q : PrivateGenerator.Program} {events : List Fields.Event} {after : World}

def PrivateMethods.program (narrow : Bool) (p : PrivateGenerator.Program) :=
  (prepare p.subject).bind fun table =>
    (collect (privateCheck narrow table) p.checks).bind fun events => .done (events,table)

def PrivateMethods.Execution (narrow : Bool) (p : PrivateGenerator.Program)
    (events : List Fields.Event) (t : World) :=
  Flow.VM.Trace expand (Flow.VM.start (PrivateMethods.program narrow p) empty)
    (Flow.VM.start (.done (events,t.table)) t.heap)

theorem PrivateMethods.split {narrow : Bool} :
    PrivateMethods.Execution narrow q events after ↔
      ∃ start : World, Runs machine (prepare q.subject) empty start.table start.heap ∧
        after.table = start.table ∧
        Runs machine (collect (privateCheck narrow start.table) q.checks) start.heap events after.heap := by
  rw [PrivateMethods.Execution,Flow.VM.execution_iff,PrivateMethods.program,Runs.bind_iff]
  constructor
  · rintro ⟨table,h,init,tail⟩
    obtain ⟨evts,t,body,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp done
    obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    exact ⟨⟨table,h⟩,init,same.symm,body⟩
  · rintro ⟨w,init,same,body⟩
    exact ⟨w.table,w.heap,init,Runs.bind_iff.mpr ⟨events,after.heap,body,
      Runs.done_iff.mpr ⟨by rw [same],rfl⟩⟩⟩

theorem PrivateMethods.execution_iff :
    PrivateMethods.Execution false q events after ↔
      ∃ w, q.subject.Ready w ∧ PrivateGenerator.Completes w q.checks events after := by
  rw [PrivateMethods.split]
  exact ⟨fun ⟨w,start,checks⟩ => ⟨w,prepare_iff.mp start,private_collect_iff.mpr checks⟩,
    fun ⟨w,start,checks⟩ => ⟨w,prepare_iff.mpr start,private_collect_iff.mp checks⟩⟩

theorem PrivateMethods.run_iff :
    PrivateMethods.Execution true q events after ↔ q.run = some (events,after) := by
  rw [PrivateMethods.split,PrivateGenerator.Program.run]
  constructor
  · rintro ⟨w,start,checks⟩
    exact following (prepare_exact.mp start) ((private_collect_exact (w:=w)).mpr checks)
  · intro ok
    obtain ⟨w,start,checks⟩ := Fields.splitBind ok
    exact ⟨w,prepare_exact.mpr start,private_collect_exact.mp checks⟩

theorem PrivateMethods.sound (run : PrivateMethods.Execution true q events after) :
    PrivateMethods.Execution false q events after := by
  have ok := PrivateMethods.run_iff.mp run
  rw [PrivateGenerator.Program.run] at ok
  obtain ⟨w,start,checks⟩ := Fields.splitBind ok
  exact PrivateMethods.execution_iff.mpr
    ⟨w,PrivateGenerator.Subject.ready start,PrivateGenerator.completed checks⟩

def PrivateMethods.Success (p : PrivateGenerator.Program) : Prop :=
  ∃ events t, PrivateMethods.Execution false p events t

theorem PrivateMethods.success_iff : PrivateMethods.Success q ↔ q.success := by
  constructor
  · rintro ⟨events,t,run⟩
    obtain ⟨w,start,tests⟩ := PrivateMethods.execution_iff.mp run
    exact ⟨w,events,t,start,tests⟩
  · rintro ⟨w,events,t,start,tests⟩
    exact ⟨_,_,PrivateMethods.execution_iff.mpr ⟨w,start,tests⟩⟩

def PrivateMethods.Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith PrivateGenerator.lexAll strict effective ts ∧
    PrivateGenerator.parse ts = some p ∧ p.checks.any PrivateGenerator.Check.invoked = true ∧
      p.helpers = helpers ∧ PrivateMethods.Success p

theorem PrivateMethods.pass_iff {helpers strict : Bool} {raw : String} :
    PrivateMethods.Pass helpers strict raw ↔ PrivateGenerator.Pass helpers strict raw :=
  ⟨fun ⟨ts,p,l,r,active,flag,h⟩ =>
      ⟨ts,p,l,r,active,flag,PrivateMethods.success_iff.mp h⟩,
    fun ⟨ts,p,l,r,active,flag,h⟩ =>
      ⟨ts,p,l,r,active,flag,PrivateMethods.success_iff.mpr h⟩⟩

theorem PrivateMethods.pass (helpers : Bool) {src header body : String}
    {ts : PrivateGenerator.Tokens} {p : PrivateGenerator.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : PrivateGenerator.lexAll body = .ok ts) (parsed : PrivateGenerator.parse ts = some p)
    (ok : p.check helpers = true) (strict : Bool) :
    PrivateMethods.Pass helpers strict (script strict src) := by
  rw [PrivateGenerator.Program.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨events,t⟩,run⟩ := (Fields.is_some p.run).mp ok.2
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,PrivateGenerator.parsed_call parsed,
    ok.1,events,t,PrivateMethods.sound (PrivateMethods.run_iff.mpr run)⟩

end JsProof.Test262.AsyncElementsComposition
