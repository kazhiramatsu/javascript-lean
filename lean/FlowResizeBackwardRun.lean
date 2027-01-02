import FlowResizeBackwardStep
import FlowSeries

/-! An instruction consumes the concrete image certified by the
preceding stores. Publish the shrunken image only after the
lastIndexOf call has observed its offset argument and its result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBackward
open TypedRABBackward (Row view)
open IteratorResize (owner span)
open TypedArrayResize (format)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABBackward.Program} {e : Element} {le : Bool} {b t full middle : Block} {r : Row}
  {xs ys : List Row} {h u : Bytes} {n v k : Nat}
open TypedResizeComposition (adjust adjust_iff)
open TypedRange (filler)
open TypedRangeComposition (member normal)
open Objects.Resizable (resized)

def refill (p : TypedRABBackward.Program) (e : Element) (middle : Block) : Code Block Unit :=
  ask (member "fill" filler e) fun _ =>
    (isolate TypedRange.start (normal .numeric (some p.size) (.fill p.needle .undef .undef))).bind fun out =>
      match out.1 with
      | .normal (.fill x fromIdx stop) =>
        require (x = .number (.ofNat p.value) ∧ fromIdx = 0 ∧ stop = p.size) <|
          .write middle (.done ())
      | _ => .blocked "expected fill"

theorem refill_run (f : Filled p e le full middle) :
    Runs machine (refill p e middle) full () middle := by
  refine ask_iff.mpr ⟨(),f.lookup.1,?_⟩
  refine Runs.bind_iff.mpr ⟨_,full,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp f.converted.2,rfl⟩,?_⟩
  exact require_iff.mpr ⟨⟨rfl,rfl,rfl⟩,Runs.write_iff.mpr (Runs.done_iff.mpr ⟨rfl,rfl⟩)⟩

def find (p : TypedRABBackward.Program) (e : Element) (le : Bool) (r : Row) : Code Block Unit :=
  .read fun b =>
    let t := resized 0 b (p.next*e.bytes)
    let invoke := ResizeProbe.call e p.backing (p.input e le b t r)
      (changing (p.edit r) b (p.next*e.bytes))
    (isolate IteratorSearch.start invoke).bind fun out =>
      require (out.1 = .normal (.primitive (.number r.expected))) <|
        .write t (.done ())

theorem find_run (step : Step p e le b r t full middle) :
    Runs machine (find p e le r) middle () t := by
  have resized := adjust_iff.mp step.shrink
  cases resized
  refine Runs.read_iff.mpr (Runs.bind_iff.mpr ⟨(.normal (.primitive (.number r.expected)),
    IteratorSearch.update IteratorSearch.start),middle,?_,?_⟩)
  · exact Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp step.result.2.2,rfl⟩
  · exact require_iff.mpr ⟨rfl,Runs.write_iff.mpr (Runs.done_iff.mpr ⟨rfl,rfl⟩)⟩

def run (p : TypedRABBackward.Program) (e : Element) (le : Bool) (job : Row × Block) : Code Block Unit :=
  (adjust 0 (p.size*e.bytes) true).bind fun ok =>
    require (ok = true) <| (refill p e job.2).bind fun _ => find p e le job.1

theorem run_row (step : Step p e le b r t full middle) :
    Runs machine (run p e le (r,middle)) b () t :=
  Runs.bind_iff.mpr ⟨true,full,Flow.VM.execution_iff.mp step.grow,
    require_iff.mpr ⟨rfl,Runs.bind_iff.mpr ⟨(),middle,refill_run step.stores,find_run step⟩⟩⟩

end JsProof.Test262.ResizeBackward
