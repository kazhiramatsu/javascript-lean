import FlowTypedResizeBlock
import FlowResizeSetTargetCall
import FlowResizeOriginCompared
import FlowTypedResizeMemory
import Test262TypedRABSetTargetStage

/-! The staged target judgment records a physical block after each
action and a packet at the next boundary. The bare relation only
requires these to agree at termination. Keep that precise scope. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open IteratorResize (Region extent)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorRegrow (Views)
open TypedRABSetTarget (Packet Command Argument Expected full)
open TypedRABSetSource (toIndex)
open TypedResizeComposition (snapshot snapshot_iff)
variable {e : Element} {r : Region} {le : Bool} {b t : Block} {xs ys p q : Packet}
  {x : Option Nat} {arg : Argument} {exit : Expected} {table : Views}
  {op : Command} {ops : List Command}
open TypedResizeComposition (adjust adjust_iff)

def Scene (e : Element) (le : Bool) (p : Packet) (b : Block) :=
  Trace (snapshot e le (unpackCells p) b) () () ()

def Act (table : Views) (e : Element) (le : Bool) (p : Packet) (b : Block) :
    Command → Block → Prop
  | .resize n,t => Trace (adjust 0 (n*e.bytes) true) b true t
  | .check ys,t =>
    ResizeOrigin.Compared (full.record e b) le b.data p.length (cell p) ys ∧ t = b
  | .call name arg x expected,t => Called (table.get name) e le b arg x expected t

theorem act_iff : Act table e le p b op t ↔ TypedRABSetTarget.Act table e le p b op t := by
  constructor
  · cases op with
    | resize => exact fun ok => .resize (adjust_iff.mp ok)
    | check =>
      rintro ⟨read,rfl⟩
      exact .compare (ResizeOrigin.compared_iff.mp read)
    | call => exact fun ok => .call (called_iff.mp ok)
  · intro ok
    cases ok with
    | resize valid => exact adjust_iff.mpr valid
    | compare read => exact ⟨ResizeOrigin.compared_iff.mpr read,rfl⟩
    | call done => exact called_iff.mpr done

def Path (table : Views) (e : Element) (le : Bool) : Packet → Block → List Command → Prop
  | p,b,[] => Scene e le p b
  | p,b,op::ops => ∃ q t, Act table e le p b op t ∧ Path table e le q t ops

theorem path_iff :
    Path table e le p b ops ↔ TypedRABSetTarget.Steps table e le p b ops := by
  induction ops generalizing p b with
  | nil =>
    exact ⟨fun ready => .done (snapshot_iff.mp ready),fun ok => by
      cases ok with | done final => exact snapshot_iff.mpr final⟩
  | cons a rest ih =>
    constructor
    · rintro ⟨_,_,one,more⟩
      exact .more (act_iff.mp one) (ih.mp more)
    · intro ok
      cases ok with
      | more one more => exact ⟨_,_,act_iff.mpr one,ih.mpr more⟩

end JsProof.Test262.ResizeSetTarget
