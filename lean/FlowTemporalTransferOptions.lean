import FlowTemporalTransferReceiver
import FlowTemporalFutureEntry

/-!
A pushed options object has a single possible fresh index. The old
relation binds an arbitrary index constrained by a miss in the old
heap and an actual property read in the new heap. Recover uniqueness
from those two facts so argument formation needs no guessed index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransferComposition
open Objects Objects.Temporal TemporalTransfer
open Values (Number Text)
open TemporalConstruct (Input)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (Realm text)
open Flow (Runs)
open TemporalWorld (Machine ensure ensure_iff)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
variable {S A : Type} {sys : Machine S} {w t u : World S} {i j : Nat} {n : Int}
  {zs zt zu : Zones} {r : Realm} {e : Endpoints} {strict : Bool} {global : Object}
  {x y : Text} {z : Zone} {m : Method} {v : Option Payload} {a : Action}
  {p : TemporalTransfer.Program} {b : Block} {name : String} {expected : Text}


theorem fresh_index {o obj : Object} (fresh : w.heap.node j = none)
    (hit : (w.push o none).heap.node j = some obj) : j = w.heap.nodes.length := by
  suffices ∀ (nodes : List Object) (i : Nat), (⟨nodes,w.heap.extra⟩ : Heap S).node i = none →
      (⟨nodes ++ [o],w.heap.extra⟩ : Heap S).node i = some obj → i = nodes.length from
    this w.heap.nodes j fresh hit
  intro nodes
  induction nodes with
  | nil =>
    intro i _ found
    cases i with
    | zero => rfl
    | succ i => cases found
  | cons a nodes ih =>
    intro i missing found
    cases i with
    | zero => cases missing
    | succ i => exact congrArg Nat.succ (ih i missing found)

theorem fresh_argument (fresh : w.heap.node j = none)
    (read : OptionReads (w.push (optionBag r x) none) j x) : j = w.heap.nodes.length := by
  obtain ⟨_,search,_⟩ := read.2.2.2 TemporalWorld.refuse
  cases search with
  | own node | missing node | parent node => exact fresh_index fresh node

def options (j : ObjectId) (x : Text) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq (TemporalWorld.checkAt 2 j (key "fractionalSecondDigits") .undef) <|
  TemporalWorld.seq (TemporalWorld.checkAt 2 j (key "roundingMode") .undef) <|
  TemporalWorld.seq (TemporalWorld.checkAt 2 j (key "smallestUnit") .undef)
    (TemporalWorld.slot j (key "timeZone") (text x))

theorem options_iff : Runs sys (options j x) w () t ↔ OptionReads w j x ∧ w = t := by
  rw [options,reads TemporalWorld.checkAt_iff,reads TemporalWorld.checkAt_iff,
    reads TemporalWorld.checkAt_iff,TemporalWorld.checked_iff]
  exact ⟨fun ⟨a,b,c,d,eq⟩ => ⟨⟨a,b,c,d⟩,eq⟩,fun ⟨⟨a,b,c,d⟩,eq⟩ => ⟨a,b,c,d,eq⟩⟩

def bag (r : Realm) (i : ObjectId) (x : Text) : TemporalWorld.Code S Unit :=
  .read fun w =>
    let j := w.heap.nodes.length
    .write (w.push (optionBag r x) none) <|
      TemporalWorld.seq (TemporalFutureComposition.gate .instant i [.object j]) (options j x)

theorem bag_iff : Runs sys (bag r i x) w () t ↔ Arguments r i x w .format t := by
  rw [bag,Runs.read_iff,Runs.write_iff,reads TemporalFutureComposition.gate_iff,options_iff]
  constructor
  · rintro ⟨enter,read,rfl⟩
    exact .options (World.push_state w (optionBag r x) none).1 rfl enter read
  · intro given
    cases given with
    | direct _ bad _ => exact False.elim (bad rfl)
    | options fresh eq enter read =>
      cases eq
      cases fresh_argument fresh read
      exact ⟨enter,read,rfl⟩

end JsProof.Test262.TemporalTransferComposition
