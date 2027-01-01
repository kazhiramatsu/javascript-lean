import FlowTemporalZoneCheck

/-!
The clock argument receives the actual next object identity in the
current heap. Allocate the timestamp payload before publishing the
new label. This order also permits clocks sensitive to prior calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}
open Objects.Temporal.ZoneString (Clock stamp)
open TemporalZone (Realm Block Program store)
variable {time : Clock} {kind : Now.Kind} {env : Realm} {a : Action} {block : Block}
  {p : Program} {sample : ISO.Bounds.Stamp}


def now (strict : Bool) (global : Object) (time : Clock) (env : Realm)
    (r : TemporalInvalid.Realm) (kind : Now.Kind) (a : Action) (x : Text)
    (z : Zone) (ok : ZoneString.parse x = some (.valid z)) : Plan S :=
  .read fun state =>
    let y := time kind z (ZoneString.accepted ok) state.1.heap.nodes.length
    (create env.proto (stamp kind y)).bind fun i => checked strict global env r kind a x i z

theorem now_iff {ok : ZoneString.parse x = some (.valid z)} :
    Trace (now strict global time env r kind a x z ok) w zs () t zt ↔
    let y := time kind z (ZoneString.accepted ok) w.heap.nodes.length
    ∃ i, TemporalZone.Made env kind y w i t ∧ zt = store zs i (stamp kind y) ∧
      TemporalZone.Checked strict env kind a x i t z zt := by
  rw [now,Trace,Flow.Counter.trace_iff,Runs.read_iff,← Flow.Counter.trace_iff]
  change Trace ((create env.proto _).bind _) w zs () t zt ↔ _
  rw [bind_iff]
  constructor
  · rintro ⟨i,u,zu,made,check⟩
    obtain ⟨created,release,labels⟩ := create_iff.mp made
    obtain ⟨ok,rfl,rfl⟩ := checked_iff.mp check
    exact ⟨i,⟨created,release⟩,labels,ok⟩
  · rintro ⟨i,⟨created,release⟩,labels,ok⟩
    exact ⟨i,t,zt,create_iff.mpr ⟨created,release,labels⟩,checked_iff.mpr ⟨ok,rfl,rfl⟩⟩

theorem observed (ok : ZoneString.parse x = some (.valid z))
    (ran : Trace (now strict global time env r kind a x z ok) w zs () t zt) :
    TemporalZone.Outcome strict time env r kind a x w t ∧ Preserved w zs t zt := by
  obtain ⟨i,made,rfl,checked⟩ := now_iff.mp ran
  obtain ⟨j,u,other,all⟩ := TemporalZone.success ok time env r kind w
  cases Option.some.inj (made.1.symm.trans other.1)
  exact ⟨.success ok rfl made all (same_check checked),preserved made.2⟩

end JsProof.Test262.TemporalZoneComposition
