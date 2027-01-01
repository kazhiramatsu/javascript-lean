import FlowAsyncIteratorTwinJobs
import FlowTraceFile
import Test262AsyncIteratorTwin

/-! The two promise observations occur in allocation order. The lanes
have different identities and final outcomes after draining the FIFO. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorTwinComposition
open AsyncIteratorTwin hiding store
open AsyncIteratorClose (leaveRequest leaving)
open AsyncIteratorCopy (Cell)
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

def Trace (p : AsyncIteratorTwin.Program) (s : World) (js : List Job) (z : World) :=
  LinearJobs.Trace processor (start p) (valid p) empty s js z

def Passed (p : AsyncIteratorTwin.Program) (z : World) :=
  ∃ s js, Trace p s js z ∧ js.length ≤ 128

theorem trace_iff {p : AsyncIteratorTwin.Program} {s z : World} {js : List Job} :
    Trace p s js z ↔ p.start = some s ∧ Reactions.Runs engine s js z ∧ valid p z = true := by
  rw [Trace,LinearJobs.trace_iff,← Flow.Linear.runs_iff,Flow.Linear.store_iff,start_eq]
  rfl

theorem passed_iff (p : AsyncIteratorTwin.Program) (z : World) :
    Passed p z ↔ AsyncIteratorTwin.Passed p z := by
  constructor
  · rintro ⟨s,js,trace,n⟩
    obtain ⟨init,run,ok⟩ := trace_iff.mp trace
    exact ⟨s,js,init,run,n,ok⟩
  · rintro ⟨s,js,init,run,n,ok⟩
    exact ⟨s,js,trace_iff.mpr ⟨init,run,ok⟩,n⟩

theorem Passed.distinct {p : AsyncIteratorTwin.Program} {z : World} (ok : Passed p z) :
    ∃ l r i x xs, (pool z).first = some l ∧ (pool z).second = some r ∧
      l.dst ≠ r.dst ∧ l.id ≠ r.id ∧ (pool z).binding = some r.id ∧
      (pool z).observations = [l.id,r.id] ∧ p.second = x::xs ∧
      r.ready.heap.extra.error = some i ∧ outcome z l.dst = some (delivered .first) ∧
      outcome z r.dst = some (.rejected (.testError i)) ∧
      (pool z).calls = [[ArrayFrom.index x,ArrayFrom.index 0]] := by
  have passed := (passed_iff _ _).mp ok
  obtain ⟨l,r,first,second,dst,id,_,_,binding,obs,_⟩ := both_observed passed
  obtain ⟨l',r',i,x,xs,f,g,more⟩ := results passed
  have el := Option.some.inj (f.symm.trans first)
  have er := Option.some.inj (g.symm.trans second)
  subst l' r'
  exact ⟨l,r,i,x,xs,first,second,dst,id,binding,obs,more⟩

def Pass := TraceFile.Pass lexAll parse Passed

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ AsyncIteratorTwin.Pass strict effective :=
  TraceFile.transport passed_iff

theorem passBoth {src header body : String} {ts : Tokens} {p : AsyncIteratorTwin.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (AsyncIteratorTwin.passBoth bind comment lex read checked mode)

end JsProof.Test262.AsyncIteratorTwinComposition
