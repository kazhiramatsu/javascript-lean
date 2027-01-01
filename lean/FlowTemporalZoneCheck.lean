import FlowTemporalZoneGetter
import FlowTemporalZoneCreate
import FlowTemporalBind

/-!
An observed result binds the object, resolves the getter and reads its
internal slot before comparing the returned identifier. A bare call
observes no getter. A normal result cannot satisfy a throw assertion.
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


def checked (strict : Bool) (global : Object) (env : Realm) (r : TemporalInvalid.Realm)
    (kind : Now.Kind) (a : Action) (x : Text) (i : ObjectId) (z : Zone) : Plan S :=
  match a with
  | .raises => lift (TemporalWorld.ensure false)
  | .normal => .done ()
  | .observed name e =>
    seq (lift (TemporalWorld.ensure (decide (kind = .zonedDateTime)))) <|
    seq (lift (TemporalWorld.binding strict global name i)) <|
    seq (getter r (env.getter .zone) i z)
      (lift (TemporalWorld.ensure (decide (label z = e.value x))))

theorem checked_iff : Trace (checked strict global env r kind a x i z) w zs () t zt ↔
    TemporalZone.Checked strict env kind a x i w z zs ∧ w = t ∧ zs = zt := by
  cases a with
  | raises =>
    rw [checked,lift_iff,TemporalWorld.ensure_iff]
    exact ⟨(fun bad => by cases bad.1.1),fun bad => False.elim bad.1⟩
  | normal =>
    rw [checked,done_iff]
    exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | observed name e =>
    rw [checked,lifted_step TemporalWorld.ensure_iff,decide_eq_true_eq,
        lifted_step TemporalWorld.binding_iff,seq_iff]
    constructor
    · rintro ⟨kind,bound,u,zu,read,last⟩
      obtain ⟨field,rfl,rfl⟩ := getter_iff.mp read
      rw [lift_iff,TemporalWorld.ensure_iff,decide_eq_true_eq] at last
      exact ⟨⟨kind,bound,field,last.1.1⟩,last.1.2,last.2⟩
    · rintro ⟨⟨kind,bound,field,same⟩,rfl,rfl⟩
      refine ⟨kind,bound,_,_,getter_iff.mpr ⟨field,rfl,rfl⟩,?_⟩
      rw [lift_iff,TemporalWorld.ensure_iff,decide_eq_true_eq]
      exact ⟨⟨same,rfl⟩,rfl⟩

theorem same_check (ok : TemporalZone.Checked strict env kind a x i w z (store zs i sample)) :
    ∀ other, TemporalZone.Checked strict env kind a x i w z (store other i sample) := by
  intro other
  cases a with
  | raises => exact False.elim ok
  | normal => trivial
  | observed => exact ⟨ok.1,ok.2.1,move_field ok.2.2.1 (store_here zs other i sample),ok.2.2.2⟩

end JsProof.Test262.TemporalZoneComposition
