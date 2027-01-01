import FlowPromiseFlowFile

/-!
An unhandled rejection has a separate terminal observation. Require one
complete trial, an empty job queue and a native rejected aggregate. The
same parsed program cannot pass the ordinary host check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

def notification : List Report → TrialCode Async.Value
  | [r] => .read fun _ => fetch r.notice .done
  | _ => .blocked "the diagnostic requires one report"

theorem notification_iff {rs : List Report} {reason : Async.Value} :
    Flow.Runs machine (notification rs) () reason () ↔
      ∃ r, rs = [r] ∧ r.notice = some reason := by
  rw [Flow.Linear.runs_iff]
  cases rs with
  | nil => exact ⟨(fun h => by cases h),fun ⟨_,e,_⟩ => by cases e⟩
  | cons r tail =>
    cases tail with
    | cons => exact ⟨(fun h => by cases h),fun ⟨_,e,_⟩ => by cases e⟩
    | nil =>
      rw [notification,effect]
      constructor
      · intro h
        cases n : r.notice with
        | none => rw [n] at h; cases h
        | some v =>
          rw [n] at h
          cases h
          exact ⟨r,rfl,n⟩
      · rintro ⟨x,e,h⟩
        cases e
        rw [h]; rfl

def Rejected (f : File) (why : Async.Value) :=
  Flow.VM.Trace expansion (Flow.VM.start ((execute f).bind notification) ())
    (Flow.VM.start (.done why) ())

theorem rejected_iff (f : File) (why : Async.Value) :
    Rejected f why ↔ ∃ r, f.Execution [r] ∧ r.notice = some why := by
  rw [Rejected,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨rs,⟨⟩,run,seen⟩
    obtain ⟨r,rfl,notice⟩ := notification_iff.mp seen
    exact ⟨r,execution_iff.mp run,notice⟩
  · rintro ⟨r,run,notice⟩
    exact ⟨[r],(),execution_iff.mpr run,notification_iff.mpr ⟨r,rfl,notice⟩⟩

theorem diagnostic_check (f : File) : f.diagnostic = true ↔ ∃ why, Rejected f why := by
  constructor
  · intro h
    obtain ⟨r,why,run,_,notice,_⟩ := File.diagnostic_reason h
    exact ⟨why,(rejected_iff ..).mpr ⟨r,run,notice⟩⟩
  · rintro ⟨why,h⟩
    obtain ⟨r,run,notice⟩ := (rejected_iff ..).mp h
    rw [File.diagnostic,File.run_iff.mpr run]
    change r.notice.isSome = true
    rw [notice]; rfl

theorem Rejected.reason {f : File} {why : Async.Value} (h : Rejected f why) :
    f.check = false ∧ ∃ r, f.Execution [r] ∧ r.world.queue = [] ∧
      r.native = true ∧ r.world.unhandled = [0] ∧
      r.world.lookup 0 = some (.settled (.rejected why)) := by
  have d := (diagnostic_check f).mpr ⟨why,h⟩
  obtain ⟨r,run,notice⟩ := (rejected_iff ..).mp h
  obtain ⟨t,_,run',quiet,_⟩ := File.diagnostic_reason d
  have same := run.unique run'
  cases same
  exact ⟨File.separate d,r,run,quiet,Report.notice_iff.mp notice⟩

theorem Rejected.excludes {f : File} {rs : List Report} {why : Async.Value}
    (h : Rejected f why) : ¬ Trace f rs := by
  intro normal
  cases h.reason.1.symm.trans ((check_iff f).mpr ⟨_,normal⟩)

def Diagnostic := TraceFile.Pass lexAll parse Rejected

theorem diagnostic_iff {strict : Bool} {effective : String} :
    Diagnostic strict effective ↔ PromiseFlow.Diagnostic strict effective := by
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

end JsProof.Test262.PromiseFlowComposition
