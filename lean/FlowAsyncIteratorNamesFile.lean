import FlowAsyncIteratorNamesJobs
import FlowTraceFile
import Test262AsyncIteratorNames

/-! The source-bound VM trace records exactly one completed call at
every input index, in addition to the result and method log checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorNamesComposition
open AsyncIteratorNames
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
open AsyncIteratorObserve (checkArray logId freshLog)
open AsyncIteratorMap (scalar multiply delivered)
open AsyncIteratorReject.Assertion (unit)
open AsyncIteratorCopy (Cell)

def Trace (p : AsyncIteratorNames.Program) (t : World) : Prop :=
  FromSyncComposition.Selected (fun s => FromAssertionComposition.handles (ops p s))
    (setup p) initial launch (valid p) 128 t

theorem trace_iff (p : AsyncIteratorNames.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromSyncComposition.selected_iff,launch_eq]; rfl

theorem Trace.indices {p : AsyncIteratorNames.Program} {t : World} (ok : Trace p t) :
    (state t).requests = series 0 p.values.length ∧
    (state t).completions = (state t).requests ∧
    (state t).completions.Nodup ∧
    ∀ i, i < p.values.length → ((state t).completions.drop i).head? = some i := by
  have ran := (trace_iff _ _).mp ok
  obtain ⟨start,finish⟩ := AsyncIteratorNames.indices ran
  exact ⟨start,finish,exact_calls ran⟩

def Pass := TraceFile.Pass lexAll parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorNames.Pass strict effective :=
  TraceFile.transport trace_iff

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorNames.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (AsyncIteratorNames.passBoth bind comment lex read checked mode)

end JsProof.Test262.AsyncIteratorNamesComposition
