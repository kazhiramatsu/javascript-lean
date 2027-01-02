import FlowResizeSetSourceTransfer
import FlowResizeOriginCompared
import FlowResizeOriginEdit
import Test262TypedRABSetSourceFlow

/-! Preserve the original evidence at each operation. The abstract
target row in a call's successor is deliberately separate from its
physical byte store. The checked path below ties the row to the
actual command result at every intermediate boundary. -/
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
open TypedRABSetSource (Packet Command)
open IteratorRegrow (Views)
variable {table : Views} {p q : Packet} {op : Command} {ops : List Command}

def Scene (fixed : Bool) (e d : Element) (le : Bool) (p : Packet) (b : Block) (h : Bytes) :=
  Image e le (unpackCells p.source) b ∧ Target fixed d le p.target h

theorem scene_iff : Scene fixed e d le p b h ↔ TypedRABSetSource.Scene fixed e d le p b h :=
  ⟨fun ok => ⟨ok.1,target_iff.mp ok.2⟩,fun ok => ⟨ok.source,target_iff.mpr ok.target⟩⟩

def Act (table : Views) (fixed : Bool) (e d : Element) (le : Bool)
    (p : Packet) (b : Block) (h : Bytes) (op : Command) (q : Packet) (u : Block) (t : Bytes) :=
  match op with
  | .update edit =>
    ∃ v, ResizeOrigin.Edited (unpackCells p.source) e le b edit v u ∧
      q = Packet.mk (pack v) p.target ∧ t = h
  | .transfer name off fail =>
    Transfer fixed (table.get name) e d le b off p.target h fail t ∧
    q.source = p.source ∧ u = b
  | .check row =>
    ResizeOrigin.Compared (dst fixed d) le h 6 (cell p.target) row ∧
    q = p ∧ u = b ∧ t = h

theorem act_iff :
    Act table fixed e d le p b h op q u t ↔
      TypedRABSetSource.Act table fixed e d le p b h op q u t := by
  constructor
  · cases op with
    | update =>
      rintro ⟨_,edit,rfl,rfl⟩
      exact .update (ResizeOrigin.edited_iff.mp edit)
    | transfer =>
      cases q
      rintro ⟨tr,eq,rfl⟩
      dsimp only at eq
      cases eq
      exact .call (transfer_iff.mp tr)
    | check =>
      rintro ⟨read,rfl,rfl,rfl⟩
      exact .compare (ResizeOrigin.compared_iff.mp read)
  · intro ok
    cases ok with
    | update edit => exact ⟨_,ResizeOrigin.edited_iff.mpr edit,rfl,rfl⟩
    | call tr => exact ⟨transfer_iff.mpr tr,rfl,rfl⟩
    | compare read => exact ⟨ResizeOrigin.compared_iff.mpr read,rfl,rfl,rfl⟩

def Path (table : Views) (fixed : Bool) (e d : Element) (le : Bool) :
    Packet → Block → Bytes → List Command → Prop
  | p,b,h,[] => Scene fixed e d le p b h
  | p,b,h,op::ops =>
    ∃ q u t, Act table fixed e d le p b h op q u t ∧ Path table fixed e d le q u t ops

theorem path_iff :
    Path table fixed e d le p b h ops ↔ TypedRABSetSource.Steps table fixed e d le p b h ops := by
  induction ops generalizing p b h with
  | nil =>
    exact ⟨fun ready => .done (scene_iff.mp ready),fun done => by
      cases done with | done scene => exact scene_iff.mpr scene⟩
  | cons a rest ih =>
    constructor
    · rintro ⟨_,_,_,one,more⟩
      exact .more (act_iff.mp one) (ih.mp more)
    · intro ran
      cases ran with
      | more one more => exact ⟨_,_,_,act_iff.mpr one,ih.mpr more⟩

end JsProof.Test262.ResizeSetSource
