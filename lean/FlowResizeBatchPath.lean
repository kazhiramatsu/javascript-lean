import FlowResizeBatchLanguage

/-! Establish the exact transition relation and its full trace for
any dispatch hook and either helper prototype shape. -/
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
open IteratorResizeEdit (Context Packet unpackCells transfer)
open TypedRABBatch (Command Transition Steps)
open ResizePacket (Step Completed)
open TypedResizeComposition (snapshot_iff)
variable {ctx : Context} {cmd : Command} {p q : Packet} {xs : List Command}
  {fn : Objects.Calls Unit} {derived : Bool}

theorem step_iff :
    Step (language fn derived ctx le e) p b cmd q d ↔ Transition ctx e le p cmd b q d := by
  constructor
  · rintro ⟨ok,⟨raw,one,last⟩,stored⟩
    exact ⟨ok,⟨raw,action_iff.mp one,last⟩,snapshot_iff.mp stored⟩
  · rintro ⟨ok,⟨raw,one,last⟩,stored⟩
    exact ⟨ok,⟨raw,action_iff.mpr one,last⟩,snapshot_iff.mpr stored⟩

theorem cons :
    Steps ctx e le p b (cmd::xs) ↔
      ∃ q d, Step (language fn derived ctx le e) p b cmd q d ∧ Steps ctx e le q d xs :=
  ⟨fun run => by cases run with | more one rest => exact ⟨_,_,step_iff.mpr one,rest⟩,
   fun ⟨_,_,one,rest⟩ => .more (step_iff.mp one) rest⟩

theorem complete_iff {script : TypedRABBatch.Script} (room : script.context.setup.initial ≤ 8) :
    Completed script.context.setup.initial script.commands
      (language fn derived script.context le e) ↔ TypedRABBatch.Complete script le e :=
  and_congr ResizePacket.helper_iff (ResizePacket.route_iff (Steps script.context e le)
    (fun _ _ live => .done live) cons (transfer (IteratorStable.empty_image e le room)))

end JsProof.Test262.ResizeBatch
