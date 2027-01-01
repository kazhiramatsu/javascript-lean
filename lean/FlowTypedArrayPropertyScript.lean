import FlowTypedArrayPropertyRead
import FlowBuiltinProbeTerminal
import FlowLinearPrefix

/-!
Run both components in one VM. The prefix chooses its site from the
setup store. In the concrete run the helper starts with the caller's
heap. The canonical run constructs a fresh sample from the site, so
the caller need not know either the holder or the descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayPropertyComposition
open Objects Flow.Linear TypedArrayProperties BuiltinProbe
open TypedArrayBrands (Store V Ref)
open TypedArrayBrandComposition (resolveRef reference_eq)
open DataViewFlow (Trace)
variable {h t u : Store} {p : Place} {e : Expectation} {pr : TypedArrayProperties.Program}
  {xs ys : List Setup} {strict : Bool}
open BuiltinProbeComposition (helper last specimen Expansion)
variable {S : Type} {call : Calls S} {exp : Expansion S} {before after : Heap S} {o : Object}


def program (pr : TypedArrayProperties.Program) (call : Calls S) :=
  Flow.LinearPrefix.compile (readProgram pr) (fun pair => helper call pair.1)

def canonical (pr : TypedArrayProperties.Program) (call : Calls Unit) :=
  Flow.LinearPrefix.compile (readProgram pr) (fun pair =>
    .write pair.1.sample (helper call pair.1))

def Run (exp : Expansion S) (call : Calls S) (pr : TypedArrayProperties.Program)
    (before : Heap S) (h : Store) (p : Place) (e : Expectation) (after : Heap S) : Prop :=
  Flow.VM.Trace (Flow.LinearPrefix.expansion exp)
    (Flow.VM.start (program pr call) ({},before))
    (Flow.VM.start (.done ((p,e),())) (h,after))

def Sample (exp : Expansion Unit) (call : Calls Unit) (pr : TypedArrayProperties.Program)
    (h : Store) (p : Place) (e : Expectation) (after : Heap Unit) : Prop :=
  Flow.VM.Trace (Flow.LinearPrefix.expansion exp)
    (Flow.VM.start (canonical pr call) ({},⟨[],()⟩))
    (Flow.VM.start (.done ((p,e),())) (h,after))

theorem run_iff :
    Run exp call pr before h p e after ↔ Checked pr h p e ∧ BuiltinProbeComposition.Result call p before after := by
  rw [Run,program,Flow.LinearPrefix.trace_iff]
  exact and_congr checked_iff BuiltinProbeComposition.trace_iff

theorem sample_iff {exp : Expansion Unit} {call : Calls Unit} {t : Heap Unit} :
    Sample exp call pr h p e t ↔ Checked pr h p e ∧ BuiltinProbeComposition.Result call p p.sample t := by
  rw [Sample,canonical,Flow.LinearPrefix.trace_iff]
  refine and_congr checked_iff ?_
  rw [Flow.VM.execution_iff,Flow.Runs.write_iff]
  exact BuiltinProbeComposition.helper_iff

theorem on_heap (ok : Checked pr h p e) (node : before.node p.holder = some o)
    (own : o.own p.key = some p.cell.descriptor) (call : Calls S) (exp : Expansion S) :
    Run exp call pr before h p e (last p before o) :=
  run_iff.mpr ⟨ok,BuiltinProbeComposition.trace_iff.mp
    (BuiltinProbeComposition.ready ok.safe node own call exp)⟩

theorem realize (ok : Checked pr h p e) (call : Calls Unit) (exp : Expansion Unit) :
    Sample exp call pr h p e (last p p.sample (specimen p)) :=
  sample_iff.mpr ⟨ok,BuiltinProbeComposition.trace_iff.mp
    (BuiltinProbeComposition.sample ok.safe call exp)⟩

end JsProof.Test262.TypedArrayPropertyComposition
