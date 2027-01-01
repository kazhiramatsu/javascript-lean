import FlowAsyncIteratorCloseEvent
import FlowLinearObserve
import FlowTraceFile
import Test262AsyncIteratorClose

/-! At quiescence the monitor separately checks that an attempt began,
the close reaction ran, the assertion observed it, and the expected
number of return calls was made. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorCloseComposition
open AsyncIteratorClose
open Flow.Linear (effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test modify_eq require store_require)
open AsyncIteratorReject.Assertion (Constructor)
open FromSyncComposition (settle on allocate settledOn submitTo)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (root source)
open Assignment.Closing (returnKey)
open Keyed.Constructor (doneKey valueKey)
open AsyncIteratorCopy (Item)
open GeneratorMeta (V)

open Flow.Linear (observe observe_iff expansion)

def checks (p : AsyncIteratorClose.Program) : List (World → Bool) :=
  [fun s => s.extra.state.started,fun s => s.extra.state.resumed,
    fun s => s.extra.state.observed,fun s => decide (s.extra.state.closes = p.returns)]

theorem checks_eq (p : AsyncIteratorClose.Program) (s : World) :
    (checks p).all (· s) = verified p s := by
  dsimp only [checks,verified]
  repeat rw [List.all_cons]
  rw [List.all_nil,Bool.and_true]
  repeat rw [Bool.and_assoc]

def Trace (p : AsyncIteratorClose.Program) (t : World) : Prop :=
  FromAssertionComposition.Passed ops [p.assertion] t ∧
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Linear.observe (checks p) (.done ())) t)
    (Flow.VM.start (.done ()) t)

theorem trace_iff (p : AsyncIteratorClose.Program) (t : World) : Trace p t ↔ Passed p t := by
  rw [Trace,FromAssertionComposition.passed_iff,Flow.VM.execution_iff,observe_iff,checks_eq,Passed]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,.done⟩⟩

theorem check_iff {p : AsyncIteratorClose.Program} : p.both = true ↔ ∃ t, Trace p t :=
  AsyncIteratorClose.check_iff.trans (exists_congr fun t => (trace_iff p t).symm)

def Pass := TraceFile.Pass lexAll parse Trace

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorClose.Pass strict effective :=
  TraceFile.transport trace_iff

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorClose.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens read check_iff checked strict

end JsProof.Test262.AsyncIteratorCloseComposition
