import FlowTemporalZoneGetter
import FlowTemporalFieldsBag

/-!
Allocate in the actual Temporal world, then use that allocation's
returned identity as the label key. Old keys are preserved even when
the initial zone map has entries outside the allocated object range.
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


variable {sample : ISO.Bounds.Stamp} {proto : Family → ObjectId}

def create (proto : Family → ObjectId) (sample : ISO.Bounds.Stamp) : Code S ObjectId :=
  (lift (TemporalFields.create proto sample.payload)).bind fun i =>
    .read fun state => .write (state.1,TemporalZone.store state.2 i sample) (.done i)

theorem create_iff : Trace (create proto sample) w zs i t zt ↔
    w.create proto sample.payload = some (i,t) ∧ w.Created proto sample.payload i t ∧
    zt = TemporalZone.store zs i sample := by
  rw [create,bind_iff]
  constructor
  · rintro ⟨j,u,_,new,rest⟩
    obtain ⟨made,rfl⟩ := lift_iff.mp new
    rw [Trace,Flow.Counter.trace_iff,Runs.read_iff,Runs.write_iff,Runs.done_iff] at rest
    obtain ⟨rfl,eq⟩ := rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hit,created⟩ := TemporalFields.create_iff.mp made
    exact ⟨hit,created,rfl⟩
  · rintro ⟨hit,created,rfl⟩
    exact ⟨i,t,zs,lift_iff.mpr ⟨TemporalFields.create_iff.mpr ⟨hit,created⟩,rfl⟩,
      Flow.Counter.trace_iff.mpr (.read (.write .done))⟩

theorem preserved (made : w.Created proto sample.payload i t) :
    Preserved w zs t (TemporalZone.store zs i sample) := by
  refine ⟨made.2.2.2.2.2.2,?_⟩
  intro j o node
  have ne : i ≠ j := by
    intro same
    subst j
    rw [made.2.1] at node
    contradiction
  exact TemporalZone.frame zs sample ne

theorem store_here (zs zt : Zones) (i : ObjectId) (sample : ISO.Bounds.Stamp) :
    TemporalZone.store zs i sample i = TemporalZone.store zt i sample i := by
  rw [TemporalZone.store,TemporalZone.store,ite_eq_left rfl,ite_eq_left rfl]

end JsProof.Test262.TemporalZoneComposition
