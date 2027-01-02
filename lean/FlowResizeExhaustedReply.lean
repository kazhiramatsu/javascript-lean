import FlowResizeTypedNextRequest
import FlowResizeExhaustedSeed
import FlowTypedArrayMember

/-! Method lookup, advancement and the two reads of the same result
are four separate executions sharing one concrete iterator state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeExhausted
open TypedRABExhausted (iteratorId Command Pair)
open IteratorResize (layout)
open IteratorIndexed (Level base)
open Objects.Iteration
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABExhausted.Program} {le done : Bool} {b t : Block}
  {w z : Level} {i j n : Nat} {v : Values.Datum} {q : Pair} {xs ys : List Command}
open StringScripts (getter)
open TypedIntrinsic (Read trace_iff)
open Objects.IteratorResult (doneKey valueKey)
open Flow.TypedIteration (pull pull_iff)
open IteratorResize (fetch)

def invoke (p : TypedRABExhausted.Program) (le : Bool) (b : Block) :
    Code Level (Objects.Completion Objects.ObjectId) :=
  pull layout (p.region.record .int8 b) (fetch p.region .int8 le b)

structure Reply (p : TypedRABExhausted.Program) (le : Bool) (b : Block)
    (w : Level) (done : Bool) (v : Values.Datum) (i : Nat) (z : Level) : Prop where
  method : Read getter w.heap iteratorId IteratorObjects.nextKey w.heap.nodes.length
    (.normal (.object base.nextId)) w.heap
  advance : Trace (invoke p le b) w (.normal i) z
  status : Read getter z.heap i doneKey z.heap.nodes.length
    (.normal (.primitive (.flag done))) z.heap
  result : Read getter z.heap i valueKey z.heap.nodes.length
    (.normal (.primitive v)) z.heap
  finished : z.cursor.source.isNone = done

theorem reply_iff : Reply p le b w done v i z ↔ TypedRABExhausted.Reply p le b w done v i z :=
  ⟨fun h => ⟨trace_iff.mp h.method,pull_iff.mp (Flow.VM.execution_iff.mp h.advance),
        trace_iff.mp h.status,trace_iff.mp h.result,h.finished⟩,
   fun h => ⟨trace_iff.mpr h.method,Flow.VM.execution_iff.mpr (pull_iff.mpr h.invoke),
        trace_iff.mpr h.status,trace_iff.mpr h.result,h.finished⟩⟩

theorem finished (closed : w.cursor.source = none) :
    Trace (invoke p le b) w (.normal i) z ↔ Indexed.finish layout w = (i,z) :=
  Flow.VM.execution_iff.trans (Flow.TypedIteration.completed closed)

theorem sticky (ran : Reply p le b w done v i z) (closed : w.cursor.source = none) :
    done = true ∧ v = .undef ∧ z.cursor.source = none ∧
    Objects.IteratorResult.create w.heap layout.object .undef true = (i,z.heap) := by
  obtain ⟨status,value,terminal,_⟩ := (reply_iff.mp ran).again closed
  refine ⟨status,value,terminal,?_⟩
  exact congrArg (fun a : Indexed.Answer StringScripts.State => (a.1,a.2.heap))
    ((finished closed).mp ran.advance)

end JsProof.Test262.ResizeExhausted
