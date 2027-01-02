import FlowResizeBatchInvoke
import FlowResizeEditCommand
import FlowResizePacketBatch

/-! A mixed program can call both typed methods and ordinary methods
on one receiver. Both branches share the memory and argument views. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open IteratorResizeEdit (Context)
open IteratorRegrow (Views)
open TypedRABBatch (Command)
open Objects (Calls)
variable {cmd : Command} {vs : Views}

def Action (vs : Views) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (t : Buffer) (d : Block) : Command → Prop
  | .common a => ResizeEdit.Action vs s e le b t d a
  | .direct x j caught => Invoked (vs.get x) s e le b j caught t d

theorem action_iff : Action vs s e le b t d cmd ↔ cmd.Runs vs s e le b t d := by
  cases cmd with
  | common => exact ResizeEdit.action_iff
  | direct => exact invoked_iff

def command (fn : Calls Unit) (derived : Bool) (vs : Views) (e : Element) :
    Command → Code Buffer Unit
  | .common a => ResizeEdit.command vs e a
  | .direct x j caught => invoke fn derived (vs.get x) e j caught

theorem commanded (fn : Calls Unit) (derived : Bool) (image : Image e le s b)
    (ok : Action vs s e le b t d cmd) :
    Runs machine (command fn derived vs e cmd) s () t := by
  cases cmd with
  | common => exact ResizeEdit.commanded image ok
  | direct => exact invoked fn derived image ok

def language (fn : Calls Unit) (derived : Bool) (c : Context) (le : Bool) (e : Element) :
    ResizePacket.Language Command e le where
  legal cmd := cmd.legal c.mode
  instruction := command fn derived c.setup.views e
  action s b a t d := Action c.setup.views s e le b t d a
  execute image one := commanded fn derived image one

end JsProof.Test262.ResizeBatch
