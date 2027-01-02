import Test262IteratorResizeEdit
import FlowResizeEditCommand
import FlowResizePacketBatch

/-! Compile borrowed commands in their parsed context, preserving
the legal-mode check and the byte image after every instruction. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open IteratorResizeEdit (Command Context Transition Packet Steps begin unpackCells transfer)
open ResizePacket (Language Step Completed)
open TypedResizeComposition (snapshot_iff)
variable {c : Context} {a : Command} {x y : Packet} {xs : List Command}

def language (c : Context) (le : Bool) (e : Element) : Language Command e le where
  legal cmd := cmd.legal c.mode
  instruction := command c.setup.views e
  action s b a t d := Action c.setup.views s e le b t d a
  execute image one := commanded image one

theorem step_iff :
    Step (language c le e) x b a y d ↔ Transition c e le x a b y d := by
  constructor
  · rintro ⟨ok,⟨raw,one,last⟩,stored⟩
    exact ⟨ok,⟨raw,action_iff.mp one,last⟩,snapshot_iff.mp stored⟩
  · rintro ⟨ok,⟨raw,one,last⟩,stored⟩
    exact ⟨ok,⟨raw,action_iff.mpr one,last⟩,snapshot_iff.mpr stored⟩

theorem cons :
    Steps c e le x b (a::xs) ↔
      ∃ y d, Step (language c le e) x b a y d ∧ Steps c e le y d xs :=
  ⟨fun run => by cases run with | more one rest => exact ⟨_,_,step_iff.mpr one,rest⟩,
   fun ⟨_,_,one,rest⟩ => .more (step_iff.mp one) rest⟩

theorem complete_iff {p : IteratorResizeEdit.Script} (room : p.context.setup.initial ≤ 8) :
    Completed p.context.setup.initial p.commands (language p.context le e) ↔
    IteratorResizeEdit.Complete p le e :=
  and_congr ResizePacket.helper_iff (ResizePacket.route_iff (Steps p.context e le)
    (fun _ _ live => .done live) cons (transfer (IteratorStable.empty_image e le room)))

end JsProof.Test262.ResizeEdit
