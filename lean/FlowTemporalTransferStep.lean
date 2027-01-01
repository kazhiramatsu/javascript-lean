import FlowTemporalTransferResolve
import FlowTemporalTransferArguments
import FlowTemporalTransferObserve

/-!
A transfer composes the resolved receiver and call, evaluated
arguments and observed completion. Argument allocation and result
allocation use different successive heaps. Both feed the next action.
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


def action (strict : Bool) (global : Object) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (i : ObjectId) (a : Action) (x : Text) : Plan S :=
  seq (lift (resolve strict global r m v i)) <|
  seq (lift (args r m i x)) (observe strict global r e m v a x)

theorem action_iff : Models (S:=S) (action strict global r e m v i a x)
    (TemporalTransfer.Step strict r e m v i a x) where
  sound := by
    intro w zs t zt run
    rw [action,lifted_step resolve_iff,seq_iff] at run
    obtain ⟨⟨src,callable,listed,path,member⟩,u,zu,sent,last⟩ := run
    obtain ⟨args,rfl⟩ := lift_iff.mp sent
    have formed := args_iff.mp args
    obtain ⟨seen,keep⟩ := observe_iff.sound last
    exact ⟨⟨src,callable,listed,path,member,u,formed,seen⟩,
      chain (unchangedLabels (args_frame formed) _) keep⟩
  complete := by
    rintro w zs t ⟨src,callable,listed,path,member,u,sent,out⟩
    obtain ⟨zt,run⟩ := (observe_iff (global:=global)).complete (zs:=zs) out
    refine ⟨zt,?_⟩
    rw [action,lifted_step resolve_iff,seq_iff]
    exact ⟨⟨src,callable,listed,path,member⟩,u,zs,lift_iff.mpr ⟨args_iff.mpr sent,rfl⟩,run⟩

def execute (strict : Bool) (global : Object) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (i : ObjectId) (b : Block) : Plan S :=
  TemporalZoneComposition.loop r (action strict global r e m v i b.action) b.xs b.form

theorem execute_iff : Models (S:=S) (execute strict global r e m v i b)
    (TemporalTransfer.Execute strict r e m v i b) :=
  TemporalZoneComposition.loop_iff (fun _ => action_iff)

def rows (strict : Bool) (global : Object) (r : Realm) (e : Endpoints) (m : Method)
    (v : Option Payload) (i : ObjectId) (bs : List Block) : Plan S :=
  TemporalZoneComposition.plain (execute strict global r e m v i) bs

theorem rows_iff {bs : List Block} : Models (S:=S) (rows strict global r e m v i bs)
    (TemporalInfinity.Sequence (TemporalTransfer.Execute strict r e m v i) bs) :=
  TemporalZoneComposition.plain_iff (fun _ => execute_iff)

theorem rows_append {as bs : List Block} :
    Trace (rows strict global r e m v i (as ++ bs)) w zs () t zt ↔
    ∃ u zu, Trace (rows strict global r e m v i as) w zs () u zu ∧
      Trace (rows strict global r e m v i bs) u zu () t zt :=
  TemporalZoneComposition.plain_append

end JsProof.Test262.TemporalTransferComposition
