import FlowTemporalTransferStep

/-!
The source payload and identity are computed by prepare, never
postulated. Its owner is checked at entry. The final receiver
property follows from preservation across the row sequence, so a
final read or guess of that property is unnecessary.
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


theorem source_ready (source : Prepared strict r p w v i u) (valid : ready p.method v = true) :
    Receiver r p.method v i u := by
  cases source with
  | constructor _ ctor =>
    exact ⟨valid,fun bad => by rw [ctor] at bad; cases bad⟩
  | receiver _ _ _ _ _ made _ =>
    obtain ⟨owner,proper⟩ := TemporalTransfer.ready_owner valid
    exact ⟨valid,fun _ => ⟨⟨_,made.2.2.2.1,owner,proper,
      by rw [← owner]; exact made.2.2.1⟩,made.2.2.2.1⟩⟩

def scriptCode (strict : Bool) (global : Object) (r : Realm) (e : Endpoints)
    (p : TemporalTransfer.Program) : Plan S :=
  (lift (prepare strict global r p)).bind fun pair =>
    seq (lift (ensure (ready p.method pair.1)))
      (rows strict global r e p.method pair.1 pair.2 p.rows)

theorem script_iff : Models (S:=S) (scriptCode strict global r e p) (Executed strict r e p) where
  sound := by
    intro w zs t zt run
    rw [scriptCode,bind_iff] at run
    obtain ⟨⟨v,i⟩,u,zu,init,ran⟩ := run
    obtain ⟨made,rfl⟩ := lift_iff.mp init
    have src := prepare_iff.mp made
    rw [lifted_step ensure_iff] at ran
    obtain ⟨steps,keep⟩ := rows_iff.sound ran.2
    have safe := chain (unchangedLabels (prepare_frame src) _) keep
    exact ⟨⟨v,i,u,src,steps,(source_ready src ran.1).later keep.heap,safe.heap⟩,safe⟩
  complete := by
    rintro w zs t ⟨v,i,u,made,steps,final,_⟩
    obtain ⟨zt,run⟩ := (rows_iff (global:=global)).complete (zs:=zs) steps
    refine ⟨zt,bind_iff.mpr ⟨(v,i),u,zs,lift_iff.mpr ⟨prepare_iff.mpr made,rfl⟩,?_⟩⟩
    rw [lifted_step ensure_iff]
    exact ⟨final.1,run⟩

theorem final_unique (left : Executed strict r e p w t) (right : Executed strict r e p w u) :
    t = u := TemporalZoneComposition.unique (script_iff (global:={})) left right

end JsProof.Test262.TemporalTransferComposition
