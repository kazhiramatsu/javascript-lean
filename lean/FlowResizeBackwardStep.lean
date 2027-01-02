import FlowResizeBackwardFill
import FlowResizeProbeConvert
import FlowResizeStableTyped
import FlowTypedResizeBlock

/-! The argument updates the search memory and executes the byte
resize before traversal resumes. Its output agrees with the logical
offset used by the search specification whenever the resize succeeds. -/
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
open IteratorSearch (Edit argument update)
open IteratorResizeCallback (Memory)
open TypedResizeComposition (adjust adjust_iff)
open ResizeStable (validate validate_iff)
open Flow.Linear (isolate_eq)
open Objects.Resizable (resized)
open ResizeProbe (offset)

def changing (a : Edit) (b : Block) (n : Nat) : TypedSearchComposition.OffsetPlan Memory :=
  (offset a).bind fun result =>
    (isolate b (adjust 0 n true)).bind fun receipt =>
      require (receipt.1 = true) (.done result)

theorem changing_eq (a : Edit) (ok : Trace (adjust 0 n true) b true t) :
    effect (changing a b n) IteratorSearch.start = some (TypedRABProbe.convert a IteratorSearch.start) := by
  rw [changing,Flow.Linear.sequence,ResizeProbe.offset_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,isolate_eq,Flow.Linear.trace_iff.mp ok]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rfl

def Invoked (p : TypedRABBackward.Program) (e : Element) (le : Bool) (middle t : Block) (r : Row) :=
  ResizeProbe.Observed view e middle p.backing (p.input e le middle t r)
    (changing (p.edit r) middle (p.next*e.bytes)) IteratorSearch.start
    (.normal (.primitive (.number r.expected))) (update IteratorSearch.start)

theorem invoked_iff (shrink : Trace (adjust 0 (p.next*e.bytes) true) middle true t) :
    Invoked p e le middle t r ↔
      TypedRABProbe.dispatch .lastIndexOf view e middle ∧
      Objects.TypedArrays.Search.Invoked p.backing (p.input e le middle t r) IteratorSearch.start
        (.normal (.primitive (.number r.expected)),update IteratorSearch.start) :=
  ResizeProbe.observed_iff (p:=p.input e le middle t r) (changing_eq (p.edit r) shrink)

structure Step (p : TypedRABBackward.Program) (e : Element) (le : Bool) (b : Block)
    (r : Row) (t full middle : Block) : Prop where
  grow : Trace (adjust 0 (p.size*e.bytes) true) b true full
  stores : Filled p e le full middle
  accepted : Trace (validate (view.record e middle)) () (.normal (view.record e middle)) ()
  length : (view.record e middle).length = some p.size
  conversion : Trace (ResizeAt.primitive (p.edit r) (.object argument)) IteratorSearch.start
    (.normal (.primitive (.number r.position))) (update IteratorSearch.start)
  shrink : Trace (adjust 0 (p.next*e.bytes) true) middle true t
  result : Invoked p e le middle t r

theorem step_iff : Step p e le b r t full middle ↔ TypedRABBackward.Step p e le b r t full middle := by
  constructor
  · intro h
    obtain ⟨method,result⟩ := (invoked_iff h.shrink).mp h.result
    exact ⟨adjust_iff.mp h.grow,filled_iff.mp h.stores,method,validate_iff.mp h.accepted,
      h.length,ResizeAt.primitive_iff.mp h.conversion,adjust_iff.mp h.shrink,result⟩
  · intro h
    have ok := adjust_iff.mpr h.shrink
    exact ⟨adjust_iff.mpr h.grow,filled_iff.mpr h.stores,validate_iff.mpr h.accepted,
      h.length,ResizeAt.primitive_iff.mpr h.conversion,ok,(invoked_iff ok).mpr ⟨h.method,h.result⟩⟩

end JsProof.Test262.ResizeBackward
