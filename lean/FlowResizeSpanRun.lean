import FlowLinearAsk
import FlowResizeSpanObserve

/-! Single-block execution. Both omitted and explicit length arguments
use the captured start, but the constructor validates the actual
post-conversion capacity. Failure preserves the resized block. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpan
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Request Method Span Prepared)
open Objects.Resizable (Block)
open IteratorResize (Region Buffer extent written)
open IteratorResizeCallback (State Memory cells)
open IteratorSearch (Edit argument update)
open TypedRABSpan (Side Piece ops request cut)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Edit}
  {m : Method} {p : Side} {b t : Block} {c : Piece} {n : Nat}
open Objects.TypedArrays.Region (Fault)
open TypedRABWindow (sub target)
variable {bytes : Objects.DataViews.Bytes}

def execute (c : Piece) (e : Element) : Code Block (Except Fault Witness) :=
  (before e c.prior).bind fun _ => .read fun b =>
    let q := request .subarray (cells c.view c.entry) c.args
    (applyEdit c.edit (c.view.record e b) q 0 (c.edit.size*e.bytes)).bind fun out =>
      match out.1 with
      | .normal span => .read fun t =>
        Flow.Linear.ask (ResizeWindow.view (sub c.view span) e t) .done
      | _ => .blocked "index conversion failed"

theorem execute_trace (path : Call c e le bytes b t) :
    ∃ out, Trace (execute c e) (extent e 4 bytes) out t ∧
      match c.want with
      | some _ => out = .ok (target (sub c.view c.span) e t)
      | none => ∃ why : Fault, out = .error why ∧ why.error = .rangeError := by
  have joined : ∀ out, Trace (ResizeWindow.view (sub c.view c.span) e t) () out () →
      Trace (execute c e) (extent e 4 bytes) out t := by
    intro out issued
    refine Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨(),b,Flow.VM.execution_iff.mp path.change,Runs.read_iff.mpr ?_⟩)
    refine Runs.bind_iff.mpr
      ⟨(.normal c.span,update IteratorSearch.start),t,Flow.VM.execution_iff.mp path.effect.setup,?_⟩
    exact Runs.read_iff.mpr (Flow.Linear.ask_iff.mpr ⟨out,issued,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩)
  have result := path.result
  cases which : c.want with
  | none =>
    rw [which] at result
    obtain ⟨_,_,why,err,ran⟩ := result
    exact ⟨_,joined _ ran,why,rfl,err⟩
  | some =>
    rw [which] at result
    exact ⟨_,joined _ result.1.2.1,rfl⟩

end JsProof.Test262.ResizeSpan
