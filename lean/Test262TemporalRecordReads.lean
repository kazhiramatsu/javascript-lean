import Test262TemporalRecordFields

/-!
Get calendar before the ordered field conversions. The message is
allowed to interpolate the bag, so also prove the ordinary conversion
to a string, including both Symbol hooks and prototype lookup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w u z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
open TemporalTypes (Seen Atom Access scan fields build)
open Objects.Conversion (toStringKey)

theorem absent {k : Key} (miss : ∀ p : Part, p.key ≠ k) (xs : Bag) (r : Realm) :
    (build r xs).own k = none := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨p,a⟩ := pair
    rw [build,Object.own_put_other _ (Ne.symm (miss p))]
    exact ih

theorem printable (h : Stored r xs j w) (printer : Printable w r fn) :
    TemporalWrong.Displayed w fn (.object j) := by
  have symbol : ∀ p : Part, p.key ≠ Key.symbol 1 := by intro p; cases p <;> decide
  have name : ∀ p : Part, p.key ≠ toStringKey := by intro p; cases p <;> decide
  have tag : ∀ p : Part, p.key ≠ Tagging.tagKey := by intro p; cases p <;> decide
  exact .object h.2 (TemporalWrong.plainPrint printer h.1 (TemporalTypes.parent _ _)
    (absent symbol _ _) (absent name _ _) (absent tag _ _))

theorem skipped {ks : List Part} (ne : Part.calendar ∉ ks) :
    scan (withCalendar id xs) ks = scan xs ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have diff : k ≠ .calendar := fun same => ne (by rw [same];exact .head _)
    have rest := ih (fun bad => ne (.tail _ bad))
    have unchanged : TemporalTypes.lookup k (withCalendar id xs) = TemporalTypes.lookup k xs := by
      rw [withCalendar,TemporalTypes.lookup,ite_eq_right diff]
    rw [scan,unchanged]
    conv => rhs; rw [scan]
    cases TemporalTypes.convert k (TemporalTypes.lookup k xs) with
    | none => rfl
    | some stage => cases stage <;> first | rfl | exact rest

structure Read (w : World S) (j : ObjectId) (f : Family) (xs : Bag) (id : Text) : Prop where
  plain : w.internal j = none
  calendar : Seen w j .calendar (some (.text id))
  recognized : CalendarId.Recognized id
  fieldsOK : Access w j (withCalendar id xs) (fields false f) .proceed

theorem read (h : Stored r (withCalendar id xs) j w) (clean : Clean r w)
    (valid : Decoded f xs val) (known : CalendarId.Recognized id) :
    Read w j f xs id := by
  have ne : Part.calendar ∉ fields false f := by cases f <;> decide
  refine ⟨h.2,h.read clean .calendar,known,TemporalTypes.access h clean ?_⟩
  rw [skipped ne,valid.sequence]

theorem Read.accepted (observed : Read w j f xs id) (host : CalendarId.Host) :
    CalendarId.Accepts host true id := observed.recognized.accepts host

end JsProof.Test262.TemporalRecord
