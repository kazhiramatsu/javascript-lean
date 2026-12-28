import Test262TemporalRegionField

/-!
Choose the source of the identifier before allocating. A missing
IANA entry is outside this recognizer and cannot by itself discharge
a RangeError assertion. Offsets and UTC use the fixed-zone evaluator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRegion
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalInvalid (text)
open TemporalZone (Realm Aux Live Action Block Form)
open Region (Clock payload)

variable {S : Type} {w t : World S} {r : Realm} {e : Aux} {k : Now.Kind}
  {x y : Text} {h : Clock} {a : Action} {i : ObjectId}

def test (k : Now.Kind) (a : Action) (x : Text) :=
  match Region.parse x with
  | none => TemporalZone.test k a x
  | some y =>
    match a with
    | .raises => false
    | .normal => true
    | .observed _ z => decide (k = Now.Kind.zonedDateTime ∧ y = z.value x)

def Checked (s : Bool) (h : Clock) (r : Realm) (k : Now.Kind) (a : Action) (x y : Text)
    (w t : World S) (i : ObjectId) : Prop :=
  match a with
  | .raises => False
  | .normal => True
  | .observed name z =>
    k = Now.Kind.zonedDateTime ∧ TemporalBuiltin.Bound s name i ∧
    Read r h y w i t ∧ y = z.value x

inductive Step (s : Bool) (h : Clock) (r : Realm) (e : Aux) (k : Now.Kind)
    (a : Action) (x : Text) (w t : World S) : Prop where
  | fixed : Region.parse x = none → TemporalZone.Step s h.fixed r e k a x w t →
      Step s h r e k a x w t
  | named {y : Text} {i : ObjectId} : (TemporalNow.path k.name).Listed →
      TemporalBuiltin.Resolved s w.heap r.root r.method (TemporalNow.path k.name) →
      Made h r k x y w i t → Checked s h r k a x y w t i → Step s h r e k a x w t

theorem effect (s : Bool) (h : Clock) (live : Live r e k w) (valid : test k a x = true) :
    ∃ t, Step s h r e k a x w t ∧ w.extendsHeap t := by
  unfold test at valid
  cases hit : Region.parse x with
  | none =>
    rw [hit] at valid
    obtain ⟨t,runFixed,pres⟩ := TemporalZone.effect s h.fixed live valid
    exact ⟨_,.fixed hit runFixed,pres⟩
  | some y =>
    rw [hit] at valid
    obtain ⟨i,t,made,pres⟩ := make h r k w hit
    refine ⟨_,.named (TemporalNow.listed k).1 (live.now.read s).1 made ?_,pres⟩
    cases a with
    | raises => cases valid
    | normal => exact trivial
    | observed name z =>
      have matched : k = Now.Kind.zonedDateTime ∧ y = z.value x := of_decide_eq_true valid
      obtain ⟨rfl,eqName⟩ := matched
      exact ⟨rfl,TemporalBuiltin.bound _ _ _,accessor (live.later pres) made,eqName⟩

end JsProof.Test262.TemporalRegion
