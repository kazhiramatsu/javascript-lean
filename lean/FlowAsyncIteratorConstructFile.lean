import FlowAsyncIteratorConstructTrial
import FlowTraceFile
import Test262AsyncIteratorConstruct

/-! Fulfilled trials and rejection assertions run through the same
processor, with distinct setup code and final counters. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorConstructComposition
open AsyncIteratorConstruct hiding store settle
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def initial (p : AsyncIteratorConstruct.Program) :=
  FromAssertionComposition.initial (model p.builder)

def start (p : AsyncIteratorConstruct.Program) : Action :=
  match p.body with
  | .rejected cs => FromAssertionComposition.start (ops p.builder) cs
  | .fulfilled xs =>
    allocate.bind fun id => (trials p.builder id xs).bind fun _ => attach id .report

theorem start_eq (p : AsyncIteratorConstruct.Program) :
    store (start p) (initial p) = p.start := by
  rw [start,Program.start]
  cases p.body with
  | rejected => exact FromAssertionComposition.start_eq _ _
  | fulfilled =>
    dsimp only
    rw [store_bind,FromSyncComposition.allocate_eq]
    dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate]
    apply store_after (trials_eq _ _ _ _); intro
    exact FromAssertionComposition.attach_eq _ _ _

def Trace (p : AsyncIteratorConstruct.Program) (t : World) :=
  FromSyncComposition.Checked (FromAssertionComposition.handles (ops p.builder))
    (start p) (valid p) 120 (initial p) t

theorem trace_iff (p : AsyncIteratorConstruct.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.checked_iff,start_eq]; rfl

theorem Trace.counts {p : AsyncIteratorConstruct.Program} {t : World} (run : Trace p t) :
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ t.tasks.lookup 0 = some (.settled unit) ∧
    t.extra.reports = [[]] ∧ t.extra.approvals = p.body.approvals ∧
    t.extra.state.checked = p.body.successes ∧ t.extra.state.closes = expectedCloses p :=
  completion ((trace_iff _ _).mp run)

def Response (reversed : Bool) (p : AsyncIteratorConstruct.Program) (t : World) :=
  p.builder.values = reversed ∧ Trace p t

theorem check_iff {reversed : Bool} {p : AsyncIteratorConstruct.Program} :
    verify reversed p = true ↔ ∃ t, Response reversed p t := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,AsyncIteratorConstruct.check_iff]
  constructor
  · rintro ⟨h,t,proof⟩; exact ⟨t,h,(trace_iff p t).mpr proof⟩
  · rintro ⟨t,h,proof⟩; exact ⟨h,t,(trace_iff p t).mp proof⟩

def Pass (reversed : Bool) := TraceFile.Pass lexAll parse (Response reversed)

theorem pass_iff {reversed strict : Bool} {effective : String} :
    Pass reversed strict effective ↔ AsyncIteratorConstruct.Pass reversed strict effective :=
  TraceFile.transport fun p t => and_congr_right fun _ => trace_iff p t

theorem passBoth {src header body : String} {ts : Tokens}
    {p : AsyncIteratorConstruct.Program} {reversed : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify reversed p = true) (strict : Bool) :
    Pass reversed strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorConstructComposition
