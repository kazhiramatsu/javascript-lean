import FlowTypedRegionConversions
import FlowTypedSetTablesRun
import Test262TypedRABSetSourceNumbers

/-! The source and destination occupy different buffers. The destination
can be a fixed view or a tracking view. An invalid typed source stops
the transfer at source validation, before any store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open TypedRABSetSource (request)
open TypedRegionComposition (construct construct_iff)
open TypedSetCopyComposition (read contents_iff)
open TypedSetCopy (slots load)
open Objects.TypedArrays.Transfer (remote rawOps)
open Flow.TypedTransfer (Execution rawPort raw_models execution_iff)
open TypedSetTablesComposition (Moved moved_iff)

def view (fixed : Bool) (d : Element) :=
  construct (request fixed d) (owner+1) ⟨.done (.ok 0),none⟩

theorem view_iff :
    Trace (view fixed d) (buffer fixed d) (.ok (dst fixed d)) (buffer fixed d) ↔
    TypedRABSetSource.Constructed fixed d :=
  construct_iff (p:=request fixed d) (x:=⟨.done (.ok 0),none⟩) ⟨fun _ => rfl,trivial⟩

def Target (fixed : Bool) (d : Element) (le : Bool) (xs : Row) (h : Bytes) :=
  xs.length = 6 ∧ Trace (read (dst fixed d) le h 0 (entries d xs)) () () ()

theorem target_iff : Target fixed d le xs h ↔ TypedRABSetSource.Target fixed d le xs h :=
  ⟨fun y => ⟨y.1,contents_iff.mp y.2⟩,fun y => ⟨y.count,contents_iff.mpr y.contents⟩⟩

def Called (a w : Witness) (le : Bool) (x : Option Nat) (xs ys : Row) (h t : Bytes) :=
  Moved a w le (offset x) (toIndex x) (entries w.view.element xs) (entries w.view.element ys) h t

theorem called_iff : Called a w le x xs ys h t ↔ TypedRABSetSource.Called a w le x xs ys h t :=
  moved_iff

def Refused (a w : Witness) (x : Option Nat) (h : Bytes) :=
  Execution (rawPort (slots a w) (load a w)) (remote a w (offset x))
    (rawOps (slots a w) (load a w)) ⟨[],h⟩ .start ⟨.source,.typeError,⟨[],h⟩⟩

theorem refused_iff : Refused a w x h ↔ TypedRABSetSource.Refused a w x h :=
  execution_iff (raw_models _ _)

end JsProof.Test262.ResizeSetSource
