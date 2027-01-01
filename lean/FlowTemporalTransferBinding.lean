import FlowTemporalTransferSource

/-!
Carry out constant declaration, the uninitialized read, assignment
of the returned value and a second read. Both the zoned object and
the rendered String use this operation, starting in an arbitrary
global environment. The existing Bound additionally gives rejection
of subsequent writes for every such environment.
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


def binding (strict : Bool) (global : Object) (name : String) (v : V) :
    TemporalWorld.Code S Unit :=
  let mode := TopLevel.Goal.script strict
  let id := key name
  match (TopLevel.Env.mk global []).declare mode id .constant with
  | none => .blocked "result declaration failed"
  | some before =>
    TemporalWorld.seq (ensure (before.read mode id).isNone)
      (match before.initialize id v with
       | none => .blocked "result initialization failed"
       | some after => ensure (decide (after.read mode id = some v)))

theorem binding_ok (strict : Bool) (global : Object) (name : String) (value : V) :
    Runs sys (binding strict global name value) w () w := by
  obtain ⟨before,after,declared,early,init,ready,_⟩ := TemporalTransfer.bound strict name value global
  unfold binding
  dsimp only
  rw [declared]
  dsimp only
  rw [early,init]
  dsimp only
  rw [ready]
  exact TemporalWorld.seq_iff.mpr ⟨_,ensure_iff.mpr ⟨rfl,rfl⟩,
    ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

theorem binding_iff {value : V} :
    Runs sys (binding strict global name value) w () t ↔ Bound strict name value ∧ w = t :=
  ⟨fun ran => ⟨TemporalTransfer.bound _ _ _,
    (TemporalWorld.deterministic (binding_ok strict global name value) ran).2⟩,
    fun ⟨_,eq⟩ => by cases eq; exact binding_ok _ _ _ _⟩

end JsProof.Test262.TemporalTransferComposition
