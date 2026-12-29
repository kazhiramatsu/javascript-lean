import Test262TemporalTableYearRead

/-!
The literal writes year, month, calendar, then any day, time and UTC
fields. PrepareCalendarFields reads them in the requested order.
Object.entries supplies a canonical string, converted without rounding.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Years
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (ascii)
open TemporalTypes (Bag Seen Access)
open TemporalMonth (decimal IntegerYear)
open TemporalYear (tailKeys keys)
open Values (Number)

def bag (p : Program) (y : Nat) : Bag :=
  tailKeys p.kind ++ [(.calendar,.text (ascii p.calendar.name)),
    (.month,.int 1),(.year,.text (decimal y))]

def initial (p : Program) (era : Bool) := (keys p.kind era).dropLast

variable {S : Type} {w : World S} {r : TemporalInvalid.Realm} {p : Program} {y i : Nat}

theorem fields (p : Program) (y : Nat) :
    TemporalTypes.lookup .calendar (bag p y) = some (.text (ascii p.calendar.name)) ∧
    TemporalTypes.lookup .year (bag p y) = some (.text (decimal y)) ∧
    TemporalTypes.lookup .month (bag p y) = some (.int 1) := by
  unfold bag
  cases p.kind <;> exact ⟨rfl,rfl,rfl⟩

theorem order (p : Program) (y : Nat) (era : Bool) :
    keys p.kind era = initial p era ++ [.year] ∧
    TemporalTypes.scan (bag p y) (initial p era) = some .proceed := by
  unfold initial bag
  cases p.kind <;> cases era <;> exact ⟨rfl,rfl⟩

structure Prepared (w : World S) (i : ObjectId) (p : Program) (y : Nat) : Prop where
  unbranded : w.internal i = none
  calendar : Seen w i .calendar (some (.text (ascii p.calendar.name)))
  month : Seen w i .month (some (.int 1))
  fields : ∀ era, keys p.kind era = initial p era ++ [.year] ∧
    Access w i (bag p y) (initial p era) .proceed
  year : Seen w i .year (some (.text (decimal y)))
  converted : IntegerYear y (.text (decimal y))
  exact : (Number.ofNat y).finiteUnits = some (false,y*2^1074)

theorem prepare (ok : TemporalTypes.Stored r (bag p y) i w)
    (clean : TemporalTypes.Clean r w) (small : y < Arrays.maxLength) : Prepared w i p y := by
  obtain ⟨calendar,year,month⟩ := fields p y
  exact ⟨ok.2,calendar ▸ ok.read clean .calendar,month ▸ ok.read clean .month,
    fun era => ⟨(order p y era).1,TemporalTypes.access ok clean (order p y era).2⟩,
    year ▸ ok.read clean .year,.digits _ ((Key.arrayIndex_iff ..).mp (Arrays.indexKey_parses small)),
    Number.natural_exact (Nat.le_trans (Nat.le_of_lt small) (by decide))⟩

end JsProof.Test262.TemporalTable.Years
