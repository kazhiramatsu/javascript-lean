import FlowTemporalZoneModels
import FlowTemporalYearRead

/-!
Ordinary property lookup and the builtin's slot check are separate.
The latter consults only the single receiver's entry in the zone map.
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


open TemporalYearComposition (get get_iff)

def Field (g i : ObjectId) (z : Zone) (w : World S) (zs : Zones) :=
  (∀ call : Calls S, call g (.object i) [] w.heap = (.normal (text (label z)),w.heap) →
    Get call w.heap i (key "timeZoneId") (.object i) 2 (.normal (text (label z)),w.heap)) ∧
  enter w.slots (.require .zonedDateTime) (.object i) [] w.heap
    (fun j _ heap => (TemporalZone.field zs w j).map (fun v => (.normal v,heap))) =
      some (.normal (text (label z)),w.heap)

theorem field_iff : Field j i z w zs ↔
    (∀ call : Calls S, call j (.object i) [] w.heap = (.normal (text (label z)),w.heap) →
      Get call w.heap i (key "timeZoneId") (.object i) 2 (.normal (text (label z)),w.heap)) ∧
    w.slots i .zonedDateTime = true ∧ TemporalZone.field zs w i = some (text (label z)) := by
  unfold Field
  refine and_congr Iff.rfl ?_
  cases eq : w.slots i .zonedDateTime with
  | false =>
    rw [enter,Gate.allows,carries,eq]
    exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
  | true =>
    rw [Objects.Temporal.accepted eq,and_iff_right rfl]
    cases TemporalZone.field zs w i with
    | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
    | some v => exact ⟨fun eq => by cases eq;rfl,fun eq => by cases eq;rfl⟩

theorem move_field (h : Field j i z w zs) (same : zs i = zt i) : Field j i z w zt := by
  obtain ⟨read,brand,slot⟩ := field_iff.mp h
  refine field_iff.mpr ⟨read,brand,?_⟩
  unfold TemporalZone.field at slot ⊢
  rw [← same]
  exact slot

def getter (r : TemporalInvalid.Realm) (g i : ObjectId) (z : Zone) : Plan S :=
  seq (lift (get ⟨r,g,g⟩ i (key "timeZoneId") (text (label z)))) <|
    .read fun state => lift (TemporalWorld.ensure
      (state.1.slots i .zonedDateTime && decide (TemporalZone.field state.2 state.1 i = some (text (label z)))))

theorem getter_iff : Trace (getter r j i z) w zs () t zt ↔ Field j i z w zs ∧ w = t ∧ zs = zt := by
  rw [getter,lifted_step get_iff,Trace,Flow.Counter.trace_iff,Runs.read_iff,← Flow.Counter.trace_iff]
  change (_ ∧ Trace (lift _) w zs () t zt) ↔ _
  rw [lift_iff,TemporalWorld.ensure_iff,Bool.and_eq_true,decide_eq_true_eq,field_iff]
  exact ⟨fun ⟨read,⟨⟨slot,readSlot⟩,eq⟩,other⟩ => ⟨⟨read,slot,readSlot⟩,eq,other⟩,
    fun ⟨⟨read,slot,readSlot⟩,eq,other⟩ => ⟨read,⟨⟨slot,readSlot⟩,eq⟩,other⟩⟩

end JsProof.Test262.TemporalZoneComposition
