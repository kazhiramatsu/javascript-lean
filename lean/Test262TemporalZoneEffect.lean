import Test262TemporalZoneCall

/-!
Derive the outcome of each assertion from the source input. A normal
result cannot prove an exception. The identifier compared with the
literal or current element comes from the returned object's new slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZone
open Objects Objects.Temporal
open Objects.Temporal.ZoneString (Zone Verdict label stamp Clock)
open GeneratorMeta (V str flag key)
open Values (Text)
open TemporalInvalid (text)

variable {S : Type} {r : Realm} {e : Aux} {k : Now.Kind}
  {w t : World S} {i : ObjectId} {x : Text} {a : Action} {s : Bool}

def Checked (s : Bool) (r : Realm) (k : Now.Kind) (a : Action) (x : Text)
    (i : ObjectId) (t : World S) (v : Zone) (zs : Zones) : Prop :=
  match a with
  | .raises => False
  | .normal => True
  | .observed name expected =>
    k = Now.Kind.zonedDateTime ∧ TemporalBuiltin.Bound s name i ∧
    Accessed r t i v zs ∧ label v = expected.value x

inductive Outcome (s : Bool) (clock : Clock) (r : Realm) (e : Aux) (k : Now.Kind)
    (a : Action) (x : Text) (w t : World S) : Prop where
  | exception {fault} :
    a = .raises → ZoneString.parse x = some (.invalid fault) →
    (∀ time zs, run time r e k x w zs = some (TemporalInvalid.raiseRange e w,zs)) →
    TemporalInvalid.Caught e w t → Outcome s clock r e k a x w t
  | success {v i} (ok : ZoneString.parse x = some (.valid v))
      {y : ZoneString.Sample v k} (read : y = clock k v (ZoneString.accepted ok) w.heap.nodes.length) :
    Made r k y w i t →
    (∀ zs, run clock r e k x w zs = some ((.normal (.object i),t),store zs i (stamp k y))) →
    (∀ zs, Checked s r k a x i t v (store zs i (stamp k y))) →
    Outcome s clock r e k a x w t

def Step (s : Bool) (clock : Clock) (r : Realm) (e : Aux) (k : Now.Kind)
    (a : Action) (x : Text) (w t : World S) :=
  (TemporalNow.path k.name).Listed ∧
  TemporalBuiltin.Resolved s w.heap r.root r.method (TemporalNow.path k.name) ∧
  Outcome s clock r e k a x w t

theorem effect (s : Bool) (clock : Clock) (live : Live r e k w) (valid : test k a x = true) :
    ∃ t, Step s clock r e k a x w t ∧ w.extendsHeap t := by
  have method := (live.now.read s).1
  have listed := (TemporalNow.listed k).1
  unfold test at valid
  cases eq : ZoneString.parse x with
  | none => rw [eq] at valid; cases valid
  | some result =>
    rw [eq] at valid
    cases result with
    | invalid why =>
      have failed : a = .raises := by cases a <;> first | rfl | cases valid
      obtain ⟨t,caught,later⟩ := exception live
      exact ⟨t,⟨listed,method,.exception failed eq (prior eq r e k w) caught⟩,later⟩
    | valid z =>
      obtain ⟨i,t,made,returned⟩ := success eq clock r e k w
      have later := made.2.2.2.2.2.2.2
      refine ⟨t,⟨listed,method,.success eq rfl made returned ?_⟩,later⟩
      intro zs
      cases a with
      | raises => cases valid
      | normal => exact trivial
      | observed name expected =>
        have matched : k = .zonedDateTime ∧ label z = expected.value x :=
          of_decide_eq_true valid
        obtain ⟨rfl,eqName⟩ := matched
        exact ⟨rfl,TemporalBuiltin.bound _ _ _,accessor (live.later later) made zs,eqName⟩

end JsProof.Test262.TemporalZone
