import FlowPromiseIdentityFile

/-! A passing source comparison can still expose an unhandled rejection
after checkpoint delivery. The same source and parsed file cannot pass
the clean gate and this gate. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseIdentityComposition
open PromiseIdentity
open Objects (ObjectId Key)
open PromiseLift (Val Heap target native builtin thenKey ctorKey initialArg otherArg log)
open PromiseLiftComposition (access access_eq)
open Flow.Linear
open Flow.Linear.Query (eval)
open Values (Datum)

def Prepared (d : Datum) :=
  Flow.VM.Trace expansion (Flow.VM.start (prepare (.replacement d)) (initial true))
    (Flow.VM.start (.done (schedule d)) (schedule d).heap)

def Delivered (d : Datum) (t : End) :=
  Flow.VM.Trace expansion (Flow.VM.start (drainOne (schedule d)) (schedule d).heap)
    (Flow.VM.start (.done t) t.heap)

theorem checkpoints (d : Datum) : Prepared d ∧ Delivered d (finalState d) := by
  rw [Prepared,Flow.Linear.trace_iff,prepare_eq,stored_start,
    Delivered,Flow.Linear.trace_iff,drain_eq,final_state]
  exact ⟨rfl,rfl⟩

theorem forwarded_checkpoint :
    Delivered .undef forwarded ∧ forwarded.heap.extra.ledger.unhandled = [] ∧
    forwarded.heap.extra.ledger.lookup 0 = some (.pending [link]) :=
  ⟨(checkpoints .undef).2,linked_job.2.2.2.2.1,linked_job.2.2.2.2.2.1⟩

structure Rejected (f : File) (d : Datum) : Prop where
  source : f = .identity (.replacement d) false
  invalid : d ≠ .undef
  prepared : Prepared d
  initiallyClean : (schedule d).heap.extra.ledger.unhandled = []
  delivered : Delivered d (rejected d)
  tested : Executed f (.identity (schedule d) (rejected d))
  history : (rejected d).heap.extra.trace = later
  empty : (rejected d).heap.extra.ledger.queue = []
  unhandled : (rejected d).heap.extra.ledger.unhandled = [1]
  fresh : ∃ id, (rejected d).typeError = some id ∧ (schedule d).heap.node id = none ∧
    (rejected d).heap.node id = some {} ∧
    (rejected d).heap.extra.ledger.lookup 1 = some (.settled (.rejected (.object id)))

theorem rejected_iff (f : File) : f.diagnostic = true ↔ ∃ d, Rejected f d := by
  constructor
  · intro ok
    obtain ⟨d,_,eq,bad,run,clean,trace,_,_,done,error,_⟩ := File.diagnostic_reason ok
    have failed := failed_job d bad
    refine ⟨d,eq,bad,(checkpoints d).1,clean,?_,(executed_iff ..).mpr run,
      trace,done,error,failed.2.2.2.2.2⟩
    rw [Delivered,Flow.Linear.trace_iff,drain_eq,failed.1]; rfl
  · rintro ⟨d,proof⟩
    rw [File.diagnostic,File.run_iff.mpr ((executed_iff ..).mp proof.tested),Option.any_some]
    change ((rejected d).heap.extra.ledger.queue.isEmpty &&
      !(rejected d).heap.extra.ledger.unhandled.isEmpty) = true
    rw [proof.empty,proof.unhandled]; rfl

theorem Rejected.excludes_success {f : File} {d : Datum} (bad : Rejected f d) :
    ∀ o, ¬Trace f o := by
  intro o ok
  have pass := (check_iff f).mpr ⟨o,ok⟩
  have error := (rejected_iff f).mpr ⟨d,bad⟩
  rw [f.gates.2,Bool.and_eq_true] at error
  rw [f.gates.1,error.2,Bool.not_true,Bool.and_false] at pass
  cases pass

def Diagnostic := TraceFile.Pass lexAll parse Rejected

theorem diagnostic_iff {strict : Bool} {effective : String} :
    Diagnostic strict effective ↔ PromiseIdentity.Diagnostic strict effective := by
  constructor
  · rintro ⟨ts,f,d,lex,read,bad⟩
    exact ⟨ts,f,lex,read,(rejected_iff _).mpr ⟨d,bad⟩⟩
  · rintro ⟨ts,f,lex,read,bad⟩
    obtain ⟨d,run⟩ := (rejected_iff f).mp bad
    exact ⟨ts,f,d,lex,read,run⟩

theorem diagnose {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.diagnostic = true)
    (strict : Bool) : Diagnostic strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (rejected_iff f) ok strict

end JsProof.Test262.PromiseIdentityComposition
