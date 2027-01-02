import FlowResizeSetTargetProxy
import FlowResizeSetSourceDense
import Test262TypedRABSetTargetDispatch

/-! There are two distinct sites for the expected TypeError.
A Number target rejects after offset conversion, before getting
any source property. A BigInt target calls the proxy while trying
to collect a temporary array and never enters set. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open IteratorResize (Region)
open TypedRABSetTarget (Packet Argument Expected)
open TypedRABSetSource (entries toIndex)
open TypedRABSetSource.Dense (ops context state slots object)
open Flow.TypedTransfer (Execution execution_iff)
open ByteConversions (Column)
variable {w : Witness} {r : Region} {e : Element} {le : Bool}
  {b t : Block} {xs ys p q : Packet} {x : Option Nat} {arg : Argument} {exit : Expected}
open Objects.TypedArrays.Transfer (Ops typed)
open Flow.TypedTransfer (Port Models standard standard_models)
open TypedRABSetTarget.Trap (world)

def Stops (w : Witness) (x : Option Nat) :=
  ∀ (S : Type) (actions : Ops S) (port : Port S), Models port actions →
    ∀ h : Objects.Heap S,
    typed actions.has (context w x).receiver = some w.id →
    actions.toNumber h (context w x).offset = some (.normal (TypedRABSetSource.numeric x),h) →
    actions.info h w.id = none →
    Execution port (context w x) actions h .start ⟨.target,.typeError,h⟩

theorem stops_iff : Stops w x ↔ TypedRABSetTarget.Stops w x :=
  ⟨fun h S actions heap brand index invalid => (execution_iff (standard_models actions)).mp
    (h S actions (standard actions) (standard_models actions) heap brand index invalid),
   fun h S actions _ model heap brand index invalid =>
    (execution_iff model).mpr (h S actions heap brand index invalid)⟩

def Unread (w : Witness) (le : Bool) (b : Block) (x : Option Nat) :=
  Execution (ResizeSetSource.port w le) (context w x) (ops w le) ⟨world.nodes,b.data⟩
    .start ⟨.target,.typeError,⟨world.nodes,b.data⟩⟩

theorem unread_iff : Unread w le b x ↔ TypedRABSetTarget.Unread w le x b :=
  execution_iff (ResizeSetSource.models w le)

def Rejected (r : Region) (e : Element) (le : Bool) (b : Block) (x : Option Nat) :=
  if big e then Interrupted else
    let w := r.record e b
    w.length = none ∧ Stops w x ∧ Unread w le b x

theorem rejected_iff : Rejected r e le b x ↔ TypedRABSetTarget.Rejected r e le b x := by
  rw [Rejected]
  constructor
  · cases k : big e with
    | true => exact fun err => .beforeSet k (interrupted_iff.mp err)
    | false =>
      exact fun err => .beforeRead k err.1 (stops_iff.mp err.2.1) (unread_iff.mp err.2.2)
  · intro ran
    cases ran with
    | beforeRead k invalid stops unread =>
      rw [k];exact ⟨invalid,stops_iff.mpr stops,unread_iff.mpr unread⟩
    | beforeSet k err => rw [k];exact interrupted_iff.mpr err

end JsProof.Test262.ResizeSetTarget
