import Test262TemporalTransfer
import FlowTemporalZoneLoop
import FlowTemporalFieldsBag
import FlowTemporalPath

/-!
Read a constructor expression once, create its receiver and install the
instance binding. A constructor-only row instead retains the original
heap and takes the constructor itself as the callee. The resulting
pair is reused across all rows.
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


def prepare (strict : Bool) (global : Object) (r : Realm) (p : TemporalTransfer.Program) :
    TemporalWorld.Code S (Option Payload × ObjectId) :=
  match p.source with
  | none => TemporalWorld.seq (ensure p.method.constructor) (.done (none,r.ctor))
  | some input =>
    TemporalWorld.seq
      (TemporalWorld.path strict global r.root r.ctor (.ctor p.method.owner.name)) <|
    match input.evaluate with
    | none => .blocked "invalid Temporal source literal"
    | some value => (TemporalFields.create r.prototype value).bind fun i =>
      TemporalWorld.seq (TemporalWorld.binding strict global "instance" i) (.done (some value,i))

theorem prepare_iff : Runs sys (prepare strict global r p) w (v,i) t ↔ Prepared strict r p w v i t := by
  unfold prepare
  constructor
  · intro run
    cases src : p.source with
    | none =>
      rw [src] at run
      obtain ⟨_,yes,done⟩ := TemporalWorld.seq_iff.mp run
      obtain ⟨ctor,rfl⟩ := ensure_iff.mp yes
      rw [Runs.done_iff] at done
      rcases done with ⟨eq,rfl⟩
      cases eq
      exact .constructor src ctor
    | some input =>
      rw [src] at run
      obtain ⟨path,run⟩ := TemporalWorld.path_step.mp run
      cases init : input.evaluate with
      | none => rw [init] at run; cases run
      | some value =>
        rw [init] at run
        obtain ⟨j,u,create,rest⟩ := Runs.bind_iff.mp run
        obtain ⟨_,bound,done⟩ := TemporalWorld.seq_iff.mp rest
        obtain ⟨bind,rfl⟩ := TemporalWorld.binding_iff.mp bound
        obtain ⟨made,created⟩ := TemporalFields.create_iff.mp create
        rw [Runs.done_iff] at done
        rcases done with ⟨eq,rfl⟩
        cases eq
        exact .receiver src init (TemporalConstruct.valid init) path made created bind
  · intro given
    cases given with
    | constructor src ctor =>
      rw [src]
      exact TemporalWorld.seq_iff.mpr ⟨_,ensure_iff.mpr ⟨ctor,rfl⟩,.done⟩
    | receiver src init _ path made created bind =>
      rw [src]
      refine TemporalWorld.path_step.mpr ⟨path,?_⟩
      rw [init]
      exact Runs.bind_iff.mpr ⟨_,_,TemporalFields.create_iff.mpr ⟨made,created⟩,
        TemporalWorld.seq_iff.mpr ⟨_,TemporalWorld.binding_iff.mpr ⟨bind,rfl⟩,.done⟩⟩

theorem prepare_frame (src : Prepared strict r p w v i t) : w.extendsHeap t := by
  cases src with
  | constructor => exact World.unchanged _
  | receiver _ _ _ _ _ made _ => exact made.2.2.2.2.2.2

end JsProof.Test262.TemporalTransferComposition
