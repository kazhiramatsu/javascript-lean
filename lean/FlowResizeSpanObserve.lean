import FlowResizeSpanEffect
import FlowResizeWindowValues
import FlowResizeWindowCreate

/-! A species construction receives the block after conversion.
Compare the successful alias and every cell, or retain the concrete
view constructor's reason for a RangeError. -/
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
open TypedRABWindow (sub output arguments)
open ResizeWindow (Picked picked_iff view view_iff Created created_iff compare_iff)
open TypedResizeComposition (Initialized initialized_iff snapshot snapshot_iff)
open Objects.DataViews (Bytes zeros)
variable {x : Span} {want : Option (List Values.Datum)} {bytes : Bytes}

def Observed (r : Region) (x : Span) (e : Element) (le : Bool) (b : Block) :
    Option (List Values.Datum) → Prop
  | none =>
    let t := sub r x
    (∀ d, Picked d) ∧ x.arguments (r.view e) .subarray = arguments t e ∧
    ∃ why : Objects.TypedArrays.Region.Fault, why.error = .rangeError ∧
      Trace (view t e b) () (.error why) ()
  | some xs =>
    let dst := output r x e b .subarray
    Created r x e b .subarray ∧ Trace (ResizeWindow.compare le xs) dst () dst

theorem observed_iff :
    Observed r x e le b want ↔ TypedRABSpan.Observed r x e le b want := by
  cases want with
  | none =>
    exact and_congr (forall_congr' fun _ => picked_iff)
      (and_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl view_iff))
  | some => exact and_congr created_iff compare_iff

structure Call (p : Piece) (e : Element) (le : Bool) (bytes : Bytes) (b t : Block) : Prop where
  writes : Initialized e le 4 4 zeros bytes
  input : Trace (snapshot e le (written 4) (extent e 4 bytes)) () () ()
  allocated : (p.view.view e).offset % e.bytes = 0 ∧ (p.view.view e).Fits (4*e.bytes)
  change : Trace (before e p.prior) (extent e 4 bytes) () b
  entry : Trace (snapshot e le p.entry b) () () ()
  effect : Effect .subarray p.view p.entry p.args p.edit e le b t
  result : Observed p.view p.span e le t p.want

theorem call_iff : Call c e le bytes b t ↔ TypedRABSpan.Call c e le bytes b t :=
  ⟨fun h => ⟨initialized_iff.mp h.writes,snapshot_iff.mp h.input,h.allocated,
      before_iff.mp h.change,snapshot_iff.mp h.entry,effect_iff.mp h.effect,
      observed_iff.mp h.result⟩,
   fun h => ⟨initialized_iff.mpr h.writes,snapshot_iff.mpr h.input,h.allocated,
      before_iff.mpr h.change,snapshot_iff.mpr h.entry,effect_iff.mpr h.effect,
      observed_iff.mpr h.result⟩⟩

end JsProof.Test262.ResizeSpan
