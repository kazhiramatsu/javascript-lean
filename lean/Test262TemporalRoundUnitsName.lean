import Test262TemporalResolution
import Test262TemporalStringPrecision
import Test262TemporalInfinityLex

/-!
Resolve the unit through exactly the supported rounding group.
The default increment is one and the mode is halfExpand. Plural and
singular units agree even on rejection. Success still needs a valid
rounded result for every unit passed to the helper.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)

def group : Family → Option Group
  | .instant | .time => some .times
  | .dateTime | .zonedDateTime => some .dayTime
  | _ => none

theorem order {f g} (ok : group f = some g) :
    Options.readOrder .round f = some (Options.roundTime g) := by
  cases f <;> cases ok <;> rfl

def round (p : Point) (x : Text) : Option Payload := do
  let g ← group p.payload.family
  let u ← UnitOrder.accepted g x
  let y ← Rounding.compute .halfExpand u p.offset p.payload
  guard y.valid
  return y

structure Answer (p : Point) (x : Text) (y : Payload) : Prop where
  chosen : ∃ g u, Options.readOrder .round p.payload.family = some (Options.roundTime g) ∧
    Options.unitName x = some u ∧ g.contains u = true ∧
    Rounding.Rounded .halfExpand u p.offset p.payload y
  valid : y.valid = true

variable {S : Type} {r : Realm} {p : Point} {i j k fn : ObjectId} {x : Text}
  {w t z : World S} {y : Payload} {strict : Bool} {u : Measure}

theorem answer (ok : round p x = some y) : Answer p x y := by
  obtain ⟨g,family,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,accepted,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,rounded,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  obtain ⟨name,belongs⟩ := UnitOrder.recognized accepted
  exact ⟨⟨_,_,order family,name,belongs,Rounding.computed rounded⟩,guard_true valid⟩

theorem Answer.family (h : Answer p x y) : y.family = p.payload.family := by
  obtain ⟨_,_,_,_,_,done⟩ := h.chosen
  generalize p.payload = a at done ⊢
  cases done <;> rfl

theorem equivalent (p : Point) (u : Measure) : round p (plural u) = round p (singular u) := by
  unfold round UnitOrder.accepted
  rw [(names u).1,(names u).2]

def run (p : Point) (x : Text) : Option Payload := do
  let u ← Options.unitName x
  guard (decide (x = singular u))
  round p x

theorem both (ok : (run p x).isSome = true) :
    ∃ y, (∃ u, x = singular u) ∧ Answer p x y ∧ Answer p (x ++ [115]) y := by
  cases test : run p x with
  | none => rw [test] at ok; cases ok
  | some y =>
    obtain ⟨u,_,next⟩ := Assign.bind_some_iff.mp test
    obtain ⟨_,yes,yesRound⟩ := Assign.bind_some_iff.mp next
    have eq : x = singular u := of_decide_eq_true (guard_true yes)
    cases eq
    exact ⟨_,⟨_,rfl⟩,answer yesRound,answer ((equivalent p u).trans yesRound)⟩

end JsProof.Test262.TemporalRoundUnits
