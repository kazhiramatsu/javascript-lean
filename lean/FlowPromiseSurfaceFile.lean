import FlowPromiseSurfaceStart
import FlowPromiseSurfaceTerm
import FlowPromiseSurfaceData
import FlowLinearObserve
import FlowTraceFile
import Test262PromiseSurface

/-! Link setup, read-only assertions and destructive observations at
the same start value. Helper selection remains fixed in both directions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseSurfaceComposition
open PromiseSurface
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

theorem assertions (s : Start) (cs : List Check) :
    Flow.Runs machine (Flow.Series.compile (check s) cs) () () () ↔
      cs.all (Check.holds s) = true := by
  induction cs with
  | nil => exact ⟨fun _ => rfl,fun _ => .done⟩
  | cons c cs ih =>
    rw [Flow.Series.cons,List.all_cons,Bool.and_eq_true,← ih,← check_iff,
      ← Query.trace,Flow.VM.execution_iff]
    exact ⟨fun ⟨⟨⟩,a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨(),a,b⟩⟩

def inspect (helper : Helpers) (f : File) (s : Start) : Query.Op Unit :=
  observe [fun _ => decide (f.required = helper),fun _ => decide (s.world.helpers = helper),
      fun _ => f.hasTest,fun _ => f.probes.isEmpty || helper == .property] <|
    (Flow.Series.compile (check s) f.checks).bind fun _ =>
      observe [fun _ => s.memory.tasks.queue.isEmpty,fun _ => s.memory.tasks.unhandled.isEmpty]
        (.done ())

theorem accepted_iff (helper : Helpers) (f : File) (s : Start) :
    Flow.VM.Trace expansion (Flow.VM.start (inspect helper f s) ())
      (Flow.VM.start (.done ()) ()) ↔ f.accepts helper s = true := by
  have paired (p q : Query.Op Unit) :
      Flow.Runs machine (p.bind fun _ => q) () () () ↔
        Flow.Runs machine p () () () ∧ Flow.Runs machine q () () () := by
    rw [Flow.Runs.bind_iff]
    exact ⟨fun ⟨⟨⟩,⟨⟩,a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨(),(),a,b⟩⟩
  rw [Flow.VM.execution_iff,inspect,observe_iff,paired,File.accepts]
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true,
    observe_iff,Flow.Runs.done_iff,assertions,and_assoc]

def Trace (helper : Helpers) (f : File) (o : Answer) :=
  Flow.VM.Trace expansion (Flow.VM.start (begin (initial helper) f.setup) ())
    (Flow.VM.start (.done o.before) ()) ∧
  Flow.VM.Trace expansion (Flow.VM.start (inspect helper f o.before) ())
    (Flow.VM.start (.done ()) ()) ∧
  Probes o.before o.before.world.heap f.probes o.after

theorem trace_iff (helper : Helpers) (f : File) (o : Answer) :
    Trace helper f o ↔ f.Execution helper o := by
  rw [Trace,Query.trace,begin_eq,accepted_iff,probes_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.begin,h.accepted,h.effects⟩⟩

theorem Trace.post {helper : Helpers} {f : File} {o : Answer}
    (tr : Trace helper f o) : f.Post helper o := ((trace_iff ..).mp tr).post

theorem file_iff (helper : Helpers) (f : File) :
    f.check helper = true ↔ ∃ o, Trace helper f o := by
  rw [f.check_iff]
  exact ⟨fun ⟨o,h⟩ => ⟨o,(trace_iff ..).mpr h⟩,fun ⟨o,h⟩ => ⟨o,(trace_iff ..).mp h⟩⟩

def Pass (helper : Helpers) := TraceFile.Pass lexAll parse (Trace helper)

theorem pass_iff {helper : Helpers} {strict : Bool} {effective : String} :
    Pass helper strict effective ↔ PromiseSurface.Pass helper strict effective :=
  TraceFile.transport (trace_iff helper)

theorem pass {src header body : String} {ts : Tokens} {f : File} {helper : Helpers}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check helper = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (file_iff helper f) ok strict

end JsProof.Test262.PromiseSurfaceComposition
