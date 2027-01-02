import JModelEnumerationPhase
import JModelAsyncMachine
import FlowClassCopyMethods
import Test262Enumerate

/-!
Ordinary getters run in the heap reached by the descriptor lookup.
After recording the real outcome, finish in the reported heap.
The harness can catch a TypeError but cannot turn a blocked read
into a JavaScript exception.
-/
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Enumeration
open Test262 Test262.Enumerate
open GeneratorMeta (V)
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {h t z : World} {q : Query} {g : Goal}

def dispatch : Flow.OrdinaryAccess.Dispatcher Context Empty Empty :=
  fun fn receiver args => Flow.Linear.emit (call fn receiver args)

theorem dispatched :
    Flow.OrdinaryAccess.Dispatches Flow.Linear.machine dispatch call := by
  intro _ _ _ _ _ _
  rw [Flow.Linear.runs_iff]
  rfl

def handle : Flow.PropertyTransfer.Handler Context :=
  Flow.PropertyTransfer.assignment dispatch box

theorem handles : Flow.PropertyTransfer.Handles ops.base handle :=
  Flow.PropertyTransfer.assignment_iff dispatched box

def collect (q : Query) (v : V) : Code World Result :=
  compile ops.factory handle (Objects.Enumerate.program q.method v)

def Seen (start : World) (q : Query) (v : V) (out : Enumerate.Trace) :=
  Ends (collect q v) start (out.result,out.events) out.heap

theorem seen_iff {v : V} {out : Enumerate.Trace} :
    Seen h q v out ↔ Objects.Enumerate.Enumerates ops h q.method v out :=
  run_iff handles

def query (q : Query) (g : Goal) : Code World Unit :=
  (Flow.Plan.action (fun s => prepare s q g) "invalid enumeration receiver").bind fun v =>
    .read fun start =>
      (collect q v).bind fun result =>
        .read fun last =>
          .write (report q v start ⟨result.1,last,result.2⟩)
            (AsyncMachine.modify fun state => finish state g result.1)

theorem query_iff :
    Ends (query q g) h () t ↔ Request h q g t := by
  rw [query,AsyncMachine.bind]
  constructor
  · rintro ⟨v,start,ready,next⟩
    have next := Flow.Runs.read_iff.mp (AsyncMachine.relation.mp next)
    obtain ⟨⟨result,events⟩,last,run,tail⟩ := Flow.Runs.bind_iff.mp next
    refine ⟨v,start,⟨result,last,events⟩,AsyncMachine.action_iff.mp ready,
      seen_iff.mp (AsyncMachine.relation.mpr run),?_⟩
    exact AsyncMachine.modify_iff.mp (AsyncMachine.relation.mpr
      (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp tail)))
  · rintro ⟨v,start,out,ready,run,last⟩
    exact ⟨v,start,AsyncMachine.action_iff.mpr ready,AsyncMachine.relation.mpr
      (.read (Flow.Runs.bind (AsyncMachine.relation.mp (seen_iff.mpr run))
        (.read (.write (AsyncMachine.relation.mp (AsyncMachine.modify_iff.mpr last))))))⟩

theorem caught {counter} (ok : Ends (query q (.throws counter)) h () t) :
    ∃ v start out, prepare h q (.throws counter) = some (v,start) ∧
      Seen start q v out ∧ out.result = .typeError ∧ t = report q v start out := by
  obtain ⟨v,start,out,ready,run,exit,reported⟩ := (query_iff.mp ok).caught
  exact ⟨v,start,out,ready,seen_iff.mpr run,exit,reported⟩

theorem returned (ok : Ends (query q g) h () t) (normal : g.expectsThrow = false) :
    ∃ v start out i, prepare h q g = some (v,start) ∧ Seen start q v out ∧
      out.result = .normal i ∧ Objects.Enumerate.ResultArray ops out i ∧
      finish (report q v start out) g (.normal i) = some t := by
  obtain ⟨v,start,out,i,ready,run,exit,array,last⟩ := (query_iff.mp ok).created normal
  exact ⟨v,start,out,i,ready,seen_iff.mpr run,exit,array,last⟩

end JsProof.JSCert.Registered.Enumeration
