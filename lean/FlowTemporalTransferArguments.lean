import FlowTemporalTransferOptions

/-!
Constructor instant bounds, direct string arguments and the four
option reads are distinct programs. Execution of the options case
adds exactly its options object, with no extra payload.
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


def args (r : Realm) (m : Method) (i : ObjectId) (x : Text) : TemporalWorld.Code S Unit :=
  match m with
  | .construct n => ensure (validInstant n)
  | .format => bag r i x
  | _ => TemporalFutureComposition.gate m.owner i [text x]

theorem direct_iff (ordinary : m.constructor = false) (plain : m ≠ .format) :
    Runs sys (TemporalFutureComposition.gate m.owner i [text x]) w () t ↔ Arguments r i x w m t := by
  rw [TemporalFutureComposition.gate_iff]
  constructor
  · rintro ⟨enter,rfl⟩
    exact .direct ordinary plain enter
  · intro given
    cases given with
    | construct => cases ordinary
    | direct _ _ enter => exact ⟨enter,rfl⟩
    | options => exact False.elim (plain rfl)

theorem args_iff : Runs sys (args r m i x) w () t ↔ Arguments r i x w m t := by
  cases m with
  | construct n =>
    rw [args,ensure_iff]
    constructor
    · rintro ⟨valid,rfl⟩
      exact .construct valid
    · intro given
      cases given with
      | construct valid => exact ⟨valid,rfl⟩
      | direct bad => cases bad
  | format => exact bag_iff
  | instant | replace | date | dateTime =>
    exact direct_iff rfl (by decide)

theorem args_frame (sent : Arguments r i x w m t) : w.extendsHeap t := by
  cases sent with
  | construct | direct => exact World.unchanged _
  | options _ eq => cases eq; exact World.push_preserves _ _ _

end JsProof.Test262.TemporalTransferComposition
