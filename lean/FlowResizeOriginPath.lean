import FlowResizeOriginEdit
import FlowResizeOriginObserve
import FlowResizePacketBatch

/-! Reuse the same packet compiler for this constructor program.
Creating a fresh result does not replace the source cells. -/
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
open TypedRABOrigin (Command Transition Steps)
open IteratorRegrow (Views)
open TypedResizeComposition (snapshot_iff)
open ResizePacket (Language Step Completed)
variable {vs : Views} {op : Command} {p q : Packet} {body : List Command}

def instruction (vs : Views) (e : Element) : Command → Code Buffer Unit
  | .construct x expected => observe (vs.get x) expected
  | .update a => edit e a

def Action (vs : Views) (s : Buffer) (e d : Element) (le : Bool)
    (b : Block) (t : Buffer) (u : Block) : Command → Prop
  | .construct x expected => Observed (vs.get x) s e d le b expected ∧ t = s ∧ u = b
  | .update a => Edited s e le b a t u

theorem action_iff :
    Action vs s e d le b t u op ↔ TypedRABOrigin.Action vs s e d le b t u op := by
  cases op with
  | update => exact edited_iff
  | construct => exact and_congr observed_iff Iff.rfl

def language (vs : Views) (d : Element) (le : Bool) (e : Element) : Language Command e le where
  legal _ := true
  instruction := instruction vs e
  action s b a t u := Action vs s e d le b t u a
  execute := by
    intro s b a t u image one
    cases a with
    | update => exact edited image one
    | construct =>
      obtain ⟨ok,rfl,_⟩ := one
      exact observe_run image ok

theorem step_iff : Step (language vs d le e) p b op q u ↔ Transition vs e d le p b op q u := by
  constructor
  · rintro ⟨_,⟨raw,one,last⟩,stored⟩
    exact ⟨⟨raw,action_iff.mp one,last⟩,snapshot_iff.mp stored⟩
  · rintro ⟨⟨raw,one,last⟩,stored⟩
    exact ⟨rfl,⟨raw,action_iff.mpr one,last⟩,snapshot_iff.mpr stored⟩

theorem cons :
    Steps vs e d le p b (op::body) ↔
      ∃ q u, Step (language vs d le e) p b op q u ∧ Steps vs e d le q u body :=
  ⟨fun run => by cases run with | more one rest => exact ⟨_,_,step_iff.mpr one,rest⟩,
   fun ⟨_,_,one,rest⟩ => .more (step_iff.mp one) rest⟩

theorem route_iff (image : Image e le (unpackCells p) b) :
    (∃ q u, ResizePacket.Route (language vs d le e) p b body q u) ↔ Steps vs e d le p b body :=
  ResizePacket.route_iff (Steps vs e d le) (fun _ _ live => .done live) cons image

end JsProof.Test262.ResizeOrigin
