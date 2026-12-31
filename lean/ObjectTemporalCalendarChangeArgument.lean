import ObjectTemporalPayload
import ObjectTemporalTags

/-!
ToTemporalCalendarIdentifier for a withCalendar call. Unlike an absent
calendar field in a property bag, an omitted argument passes undefined
to the conversion. A branded object supplies its internal calendar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CalendarChange
open Values (Text)

/-- The string parser can be supplied by the surrounding calendar model.
    No property read, user conversion or parser runs on the slot branch. -/
inductive Decision where
  | typeError | rangeError | found (id : Text)

abbrev Resolve := Text → Decision

def receives : Family → Bool
  | .date | .dateTime | .zonedDateTime => true
  | _ => false

def carries : Family → Bool
  | .date | .dateTime | .monthDay | .yearMonth | .zonedDateTime => true
  | _ => false

def argument : List Value → Value
  | [] => .undef
  | x::_ => x

def identify (resolve : Resolve) (slot : ObjectId → Option Text) : Value → Decision
  | .object i => match slot i with
    | some id => .found id
    | none => .typeError
  | .primitive (.text s) => resolve s
  | _ => .typeError

def convert (resolve : Resolve) (slot : ObjectId → Option Text) (args : List Value) :=
  identify resolve slot (argument args)

theorem missing (resolve : Resolve) (slot : ObjectId → Option Text) :
    convert resolve slot [] = .typeError ∧ convert resolve slot [.undef] = .typeError :=
  ⟨rfl,rfl⟩

theorem readsSlot {slot : ObjectId → Option Text} {i : ObjectId} {id : Text}
    (has : slot i = some id) (resolve : Resolve) :
    convert resolve slot [.object i] = .found id := by
  simp only [convert,argument,identify,has]

theorem mandatory (resolve : Resolve) (slot : ObjectId → Option Text)
    (iso : resolve ISO.isoId = .found ISO.isoId) :
    convert resolve slot [.primitive (.text ISO.isoId)] = .found ISO.isoId := iso

end JsProof.Objects.Temporal.CalendarChange
