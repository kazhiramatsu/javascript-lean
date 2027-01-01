import FlowTemporalTransferEpoch
import FlowTemporalTransferBinding

/-!
Convert the instant to a local civil time using the checked clock
and Gregorian reconstruction. Bind the actual rendered string and
compare its last six UTF-16 units. The stated explicit-offset suffix
then follows from Transfer.last_six.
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


def render (strict : Bool) (global : Object) (n : Int) (z : Zone) (name : String)
    (expected : Text) : TemporalWorld.Code S Unit :=
  match Epoch.wall n (zoneNS z) with
  | none => .blocked "wall time out of range"
  | some civil =>
    let actual := Render.combined .auto civil ++ suffix z
    TemporalWorld.seq (binding strict global name (text actual)) <|
      ensure (decide (six actual = expected))

def Rendered (strict : Bool) (n : Int) (z : Zone) (name : String) (expected : Text) :=
  ∃ c, Epoch.Local n (zoneNS z) c ∧
    Bound strict name (text (Render.combined .auto c ++ suffix z)) ∧
    six (Render.combined .auto c ++ suffix z) = expected ∧ expected = suffix z

theorem render_iff : Runs sys (render strict global n z name expected) w () t ↔
    Rendered strict n z name expected ∧ w = t := by
  unfold render
  constructor
  · intro ran
    cases wall : Epoch.wall n (zoneNS z) with
    | none => rw [wall] at ran; cases ran
    | some c =>
      rw [wall] at ran
      obtain ⟨_,bind,last⟩ := TemporalWorld.seq_iff.mp ran
      obtain ⟨bound,rfl⟩ := binding_iff.mp bind
      obtain ⟨ok,eq⟩ := ensure_iff.mp last
      have same := of_decide_eq_true ok
      exact ⟨⟨c,wall_iff.mp wall,bound,same,same.symm.trans (Transfer.last_six _ z)⟩,eq⟩
  · rintro ⟨⟨_,wall,bound,same,_⟩,rfl⟩
    rw [wall_iff.mpr wall]
    exact TemporalWorld.seq_iff.mpr ⟨_,binding_iff.mpr ⟨bound,rfl⟩,
      ensure_iff.mpr ⟨decide_eq_true same,rfl⟩⟩

end JsProof.Test262.TemporalTransferComposition
