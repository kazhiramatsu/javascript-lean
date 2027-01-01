import FlowPromiseStaticFile

/-!
The diagnostic path uses exactly the same commands as the ordinary
client. Only its terminal check changes. The lone outstanding promise
must actually contain a rejection. The same program cannot pass both.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseStaticComposition
open PromiseStatic
open PromiseTry (State)
open PromiseTryComposition (Code checks)
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

def Rejected (f : File) (t : State) :=
  Flow.VM.Trace expansion (Flow.VM.start
    (PromiseTryComposition.exit (execute f) fun s => decide (s.world.tasks.unhandled = [0])) {})
    (Flow.VM.start (.done ()) t)

theorem rejected_iff (f : File) (t : State) :
    Rejected f t ↔ f.Execution t ∧ Notification t := by
  rw [Rejected,PromiseTryComposition.exit_iff,execute_eq,File.run_iff,← notification_iff,
    noticed,PromiseTryComposition.conditions]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]

theorem diagnostic_check (f : File) : f.diagnostic = true ↔ ∃ t, Rejected f t := by
  rw [File.diagnostic_iff]
  exact ⟨fun ⟨t,h⟩ => ⟨t,(rejected_iff ..).mpr h⟩,fun ⟨t,h⟩ => ⟨t,(rejected_iff ..).mp h⟩⟩

theorem Rejected.reason {f : File} {t : State} (h : Rejected f t) :
    f.check = false ∧ Facts t f ∧ ∃ r, t.world.tasks.lookup 0 = some (.settled (.rejected r)) := by
  have d := (diagnostic_check f).mpr ⟨_,h⟩
  obtain ⟨_,s,r,exec,_,seen⟩ := File.diagnostic_reason d
  cases exec.unique ((rejected_iff f t).mp h).1
  exact ⟨File.separate d,exec.facts,r,seen⟩

theorem Rejected.excludes {f : File} {s t : State}
    (h : Rejected f t) : ¬ Trace f s := by
  intro normal
  cases h.reason.1.symm.trans ((check_iff f).mpr ⟨_,normal⟩)

def Diagnostic := TraceFile.Pass lexAll parse Rejected

theorem diagnostic_iff {strict : Bool} {effective : String} :
    Diagnostic strict effective ↔ PromiseStatic.Diagnostic strict effective := by
  constructor
  · rintro ⟨ts,f,t,token,read,run⟩
    exact ⟨ts,f,token,read,(diagnostic_check f).mpr ⟨_,run⟩⟩
  · rintro ⟨ts,f,token,read,ok⟩
    obtain ⟨t,run⟩ := (diagnostic_check f).mp ok
    exact ⟨ts,f,t,token,read,run⟩

theorem diagnose {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.diagnostic = true)
    (strict : Bool) : Diagnostic strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (diagnostic_check f) ok strict

end JsProof.Test262.PromiseStaticComposition
