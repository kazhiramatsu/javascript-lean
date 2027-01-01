import FlowAsyncIteratorIsolationHook
import FlowTraceFile
import Test262AsyncIteratorIsolation

/-! Every accepted result exposes both an ordinary get of the original
binding and, for a modified next method, an unadvanced iterator. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorIsolationComposition
open AsyncIteratorIsolation
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open AsyncIteratorCopy (Ready World Handler start listen withHeap delivered success check)
open AsyncIteratorCopyComposition (Action pull)

def launch : Action :=
  (pull 0).bind fun _ => FromSyncComposition.notify 0 1 .compare .notify

theorem launch_eq (p : AsyncIteratorIsolation.Program) :
    FromSyncComposition.launchWith (prepare p) start launch = p.launch := by
  rw [FromSyncComposition.launchWith,prepare_eq,launch,Program.launch]
  apply continue_eq; intro
  apply store_after (AsyncIteratorCopyComposition.pull_eq _ _); intro
  exact FromSyncComposition.notify_eq _ _ _ _ _ (listen := listen)
    (fun _ _ _ _ => FromSyncComposition.on_eq ..)

def Trace (p : AsyncIteratorIsolation.Program) (t : World) :=
  FromSyncComposition.Prepared (handles p) (prepare p) start launch (valid p) 80 t

theorem trace_iff (p : AsyncIteratorIsolation.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.prepared_iff,launch_eq]; rfl

theorem Trace.binding {p : AsyncIteratorIsolation.Program} {t : World} (run : Trace p t) :
    ∀ call, Get call t.extra.ready.heap p.site.location p.site.property (.object p.site.location)
      t.extra.ready.heap.nodes.length (.normal p.site.saved,t.extra.ready.heap) :=
  original_value ((trace_iff _ _).mp run)

theorem Trace.inactive {p : AsyncIteratorIsolation.Program} {t : World} (run : Trace p t)
    (patched : p.site = .next) :
    ∃ id, t.extra.ready.heap.extra.active = some (id,.array ⟨some source,.value,0⟩) :=
  AsyncIteratorIsolation.inactive ((trace_iff _ _).mp run) patched

theorem check_iff {p : AsyncIteratorIsolation.Program} : p.both = true ↔ ∃ t, Trace p t :=
  AsyncIteratorIsolation.check_iff.trans (exists_congr fun t => (trace_iff p t).symm)

def Pass := TraceFile.Pass lexAll parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorIsolation.Pass strict effective :=
  TraceFile.transport trace_iff

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorIsolation.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorIsolationComposition
