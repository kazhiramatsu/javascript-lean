import ObjectIntlDateCalendar
import ObjectIntlDatePlainFields
import ObjectIntlDateKindRange

/-!
Temporal §§15.6.8, 15.6.15 and 15.6.19, with a default formatter. Check family equality before preparing either record. The Gregorian formatter may consume ISO plain inputs. Only an incompatible non-ISO calendar causes this RangeError. Plain dates use noon, plain date-times keep their wall clock.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCalendar
open Temporal (Payload Family)
open DatePlain (Shape Request)
open Values (Text)
variable {S A : Type} {s : State S} {i j : ObjectId} {p q : Payload} {c d : Text}

theorem Live.slots (x : Live s i p c) (f) :
    s.world.slots i f = decide (p.family = f) := by
  rw [Temporal.World.slots,x.internal]

theorem Live.typed (x : Live s i p c) (supported : p.family ≠ .duration) :
    DateKind.supported s.world.slots (.object i) = true :=
  DateKind.identified supported ((x.slots p.family).trans (decide_eq_true rfl))

theorem homogeneous (x : Live s i p c) (y : Live s j q d) (ok : p.family ≠ .duration)
    (same : p.family = q.family) :
    DateKind.conflict s.world.slots (.object i) (.object j) = false := by
  have other : q.family ≠ .duration := by rw [←same]; exact ok
  have all : DateKind.kinds.all (fun f => !Temporal.carries s.world.slots f (.object i) ||
        Temporal.carries s.world.slots f (.object j)) = true := by
    apply (Values.checked_all ..).mpr
    intro f _
    change (!s.world.slots i f || s.world.slots j f) = true
    rw [x.slots,y.slots,same]
    cases decide (q.family = f) <;> rfl
  rw [DateKind.conflict,DateKind.same,x.typed ok,y.typed other,all];rfl

structure Record where
  epoch : Int
  format : DatePlain.Request

def wall : Payload → Int
  | .date date => date.utc {hour:=12}
  | .dateTime date time => date.utc time
  | _ => 0

def choice (p : Payload) : Shape :=
  if p.family = .date then .date else .dateTime

def result (p : Payload) : Record := ⟨wall p,DatePlain.plain (choice p)⟩

def handle (active : Text) (p : Payload) (c : Text) : Option (Except Unit Record) := do
  guard (Plain p)
  if c = iso ∨ c = active then
    return .ok ⟨wall p,← DatePlain.get (choice p) false ⟨[],none⟩⟩
  return .error ()

theorem accepted (plain : Plain p) (ok : c = iso ∨ c = active) :
    handle active p c = some (.ok (result p)) := by
  unfold handle
  have g : (guard (Plain p) : Option Unit) = some () := by
    unfold guard;rw [ite_eq_left plain];rfl
  rw [g]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [ite_eq_left ok]
  cases h : choice p <;> rw [result,h] <;> rfl

theorem rejected (plain : Plain p) (bad : c ≠ iso) (other : c ≠ active) :
    handle active p c = some (.error ()) := by
  unfold handle
  have g : (guard (Plain p) : Option Unit) = some () := by
    unfold guard;rw [ite_eq_left plain];rfl
  rw [g]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [ite_eq_right (fun h => h.elim bad other)];rfl

end JsProof.Objects.Intl.DateCalendar
