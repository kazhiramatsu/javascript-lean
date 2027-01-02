import Test262DynamicHandledThen
import FlowLinear

/-!
A continuation reads the actual store reached by the preceding job.
Use this operation for both subscriptions, settlement of the import
and the handler result. The final callback publishes the report's
own task table. Both success and assertion failure return a promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.HandledThen
open Test262 Test262.DynamicHandledThen
open DynamicActive (Tasks)
open ModuleImportSpace (namespaceValue)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch)
variable {S A : Type} {s : Tasks} {r : Report} {id : Nat} {passed : Bool}

def tick (f : S → Option S) (rest : Code S A) : Code S A :=
  .read fun state => fetch (f state) fun next => .write next rest

theorem tick_eq (f : S → Option S) (rest : Code S A) (s : S) :
    effect (tick f rest) s = (f s >>= effect rest) := by
  rw [tick,effect]
  cases f s <;> rfl

def report (f : S → Option A) (state : A → S) : Code S A :=
  .read fun s => fetch (f s) fun out => .write (state out) (.done out)

theorem report_eq (f : S → Option A) (state : A → S) (s : S) :
    effect (report f state) s = (f s).map (fun out => (out,state out)) := by
  rw [report,effect]
  cases f s <;> rfl

def attachJobs (id : Nat) (rest : Code Tasks A) : Code Tasks A :=
  .read fun before => tick (fun e => e.alloc.subscribe id ()) <|
    tick (fun e => e.alloc.subscribe before.fresh ()) rest

theorem attach_eq (rest : Code Tasks A) :
    effect (attachJobs id rest) s = (attach s id >>= effect rest) := by
  rw [attachJobs,effect,tick_eq,attach]
  cases s.alloc.subscribe id () with
  | none => rfl
  | some e => exact tick_eq (fun t => t.alloc.subscribe s.fresh ()) rest e

def jobs (id : Nat) (passed : Bool) : Code Tasks Report :=
  .read fun s => attachJobs id <|
    tick (fun tasks => tasks.settle id namespaceValue) <|
      tick (fun tasks => receive tasks s.fresh passed) <|
        report (fun tasks => notify tasks (s.fresh+1)) Report.state

theorem jobs_eq :
    effect (jobs id passed) s = (drive s id passed).map (fun r => (r,r.state)) := by
  rw [jobs,effect,attach_eq,drive]
  cases attach s id with
  | none => rfl
  | some first =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [tick_eq]
    cases first.settle id namespaceValue with
    | none => rfl
    | some second =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [tick_eq]
      cases receive second s.fresh passed with
      | none => rfl
      | some third =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [report_eq]

theorem jobs_iff :
    Runs machine (jobs id passed) s r r.state ↔ drive s id passed = some r := by
  rw [Flow.Linear.runs_iff,jobs_eq]
  cases drive s id passed with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem observed (ran : Runs machine (jobs 0 passed) ready r r.state) : Observed passed r := by
  obtain ⟨out,result,seen⟩ := DynamicHandledThen.run passed
  cases Option.some.inj (result.symm.trans (jobs_iff.mp ran))
  exact seen

end JsProof.JSCert.Registered.HandledThen
