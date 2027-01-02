import FlowResizeOriginReturned
import Test262TypedRABOrigin

/-! A subsequent constructor observes the source after the last
resize. A rejected extent is different from a valid zero-length
result. Every fresh target address must give the specified packet. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOrigin
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (geometry target plan plan_iff)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes)
open ForOf.Resize (scalar observed)
open TypedCtorCopy (readAt)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (Packet unpackCells)
open TypedRABOrigin (Cells)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {le : Bool} {r : Region} {s t : Buffer} {b u : Block}
  {h k : Bytes} {src w : Witness} {n i id : Nat} {xs : Cells} {ys : Packet}
open TypedRABOrigin (column values)
variable {expected : Option Packet}

def Observed (r : Region) (s : Buffer) (e d : Element) (le : Bool) (b : Block) :
    Option Packet → Prop
  | none => Trace (select (r.record e b) d) () .invalid ()
  | some ys => ∃ n, ∀ id, owner < id → Returned (r.record e b) d n id le b.data (column r s) ys

theorem observed_iff : Observed r s e d le b expected ↔
    TypedRABOrigin.Observed r s e d le b expected := by
  constructor
  · intro ok
    cases expected with
    | none =>
      have invalid := select_iff.mp ok
      exact .invalid invalid (fun _ => by rw [invalid];rfl)
    | some =>
      obtain ⟨_,all⟩ := ok
      exact .created (fun id fresh => returned_iff.mp (all id fresh))
  · intro ok
    cases ok with
    | invalid hit => exact select_iff.mpr hit
    | created all => exact ⟨_,fun id fresh => returned_iff.mpr (all id fresh)⟩

def observe (r : Region) (expected : Option Packet) : Code Buffer Unit :=
  .read fun s => match r.length s.size,expected with
    | none,none => .done ()
    | some n,some ys => require (values (column r s) n = ys) (.done ())
    | _,_ => .blocked "unexpected constructor outcome"

theorem observe_run (image : Image e le s b) (ok : Observed r s e d le b expected) :
    Runs machine (observe r expected) s () s := by
  rw [observe,Runs.read_iff,← IteratorResize.measured image]
  cases expected with
  | none =>
    cases plan_iff.mp (select_iff.mp ok) with
    | invalid len => rw [len]; exact .done
  | some =>
    obtain ⟨n,all⟩ := ok
    have fresh := all (owner+1) (Nat.lt_succ_self _)
    obtain ⟨k,_,read⟩ := fresh.bytes
    have len : (r.record e b).length = some n := by
      cases TypedGetterComposition.shape_iff.mp fresh.layout with | copied len _ => exact len
    rw [len]
    exact require_iff.mpr ⟨TypedCtorNewComposition.expect_iff.mp read.copied,.done⟩

end JsProof.Test262.ResizeOrigin
