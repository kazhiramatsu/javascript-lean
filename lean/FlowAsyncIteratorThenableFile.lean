import FlowAsyncIteratorThenableDriver
import FlowTraceFile
import Test262AsyncIteratorThenable

/-! The source fixes the observation profile. A cleanup report with
one undefined argument remains distinct from a zero-argument report.
Both statements quantify over each mode's effective script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThenableComposition
open AsyncIteratorThenable hiding store
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Objects Iteration
open GeneratorMeta (V)
open AsyncFromSync (Payload)
open Assign (lengthKey indexKey)
open IteratorCells.Id (source)
open Assignment.Closing (returnKey)

def Trace (p : AsyncIteratorThenable.Program) (t : World) : Prop :=
  FromSyncComposition.Checked (FromAssertionComposition.handles ops) (start p)
    (valid p) 64 initial t

theorem trace_iff (p : AsyncIteratorThenable.Program) (t : World) :
    Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.checked_iff,start_eq]; rfl

theorem Trace.once {p : AsyncIteratorThenable.Program} {t : World} (run : Trace p t)
    (present : p.request.source.behavior.isSome = true) :
    t.extra.state.fetched = 1 ∧ t.extra.state.invoked = 1 :=
  ((trace_iff p t).mp run).once present

theorem Trace.cleanup {p : AsyncIteratorThenable.Program} {t : World} {n : Nat}
    (run : Trace p t) (kind : p.check = .cleanup n) :
    result t 1 = some emptyThrow ∧ result t 0 = some emptyThrow ∧
    t.extra.reports = [[.scalar .undef]] ∧ t.extra.reports ≠ [[]] ∧
    t.extra.state.closed = 1 ∧ t.extra.state.compared = true :=
  ((trace_iff p t).mp run).cleanup kind

def Response (kind : Profile) (p : AsyncIteratorThenable.Program) (t : World) :=
  p.check.profile = kind ∧ Trace p t

theorem check_iff {kind : Profile} {p : AsyncIteratorThenable.Program} :
    verify kind p = true ↔ ∃ t, Response kind p t := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,AsyncIteratorThenable.check_iff]
  constructor
  · rintro ⟨h,t,proof⟩; exact ⟨t,h,(trace_iff p t).mpr proof⟩
  · rintro ⟨t,h,proof⟩; exact ⟨h,t,(trace_iff p t).mp proof⟩

def Pass (kind : Profile) := TraceFile.Pass lexAll parse (Response kind)

theorem pass_iff {kind : Profile} {strict : Bool} {effective : String} :
    Pass kind strict effective ↔ AsyncIteratorThenable.Pass kind strict effective :=
  TraceFile.transport fun p t => and_congr_right fun _ => trace_iff p t

theorem passBoth {src header body : String} {ts : Tokens}
    {p : AsyncIteratorThenable.Program} {kind : Profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify kind p = true) (strict : Bool) :
    Pass kind strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorThenableComposition
