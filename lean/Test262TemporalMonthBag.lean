import Test262TemporalMonthRead
import ObjectArrayIndex

/-!
Read a fresh property bag in the order specified by PrepareCalendarFields.
The last Get is the year. Object.entries supplies a canonical decimal
string and the two numeric loop forms supply a Number. Both denote the
same integer exactly, using the array-index grammar and binary64 bounds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (ascii)
open TemporalTypes (Bag Atom Part Seen Access convert)
open TemporalYear (keys)
open Values (Number)
set_option exponentiation.threshold 4096

def decimal (n : Nat) : Values.Text := (Nat.toDigits 10 n).map Char.toNat

def yearAtom (p : Program) (n : Nat) : Atom :=
  if p.source.stringYear then .text (decimal n) else .int n

def lead (c : Calendar) (k : CalendarYear.Kind) : Bag :=
  let tag := (Part.calendar, Atom.text (ascii c.name))
  let date := [tag,(.day,.int 1)]
  let time := (.minute,.int 34)::(.hour,.int 12)::date
  match k with
  | .date => date
  | .dateTime => time
  | .yearMonth => [tag]
  | .zoned => (.timeZone,.text (ascii "UTC"))::time

def bag (p : Program) (y m : Nat) : Bag :=
  lead p.calendar p.kind ++ [(.month,.int m),(.year,yearAtom p y)]

def prefixFields (p : Program) (era : Bool) :=
  (keys p.kind era).dropLast

variable {S : Type} {w : World S} {r : TemporalInvalid.Realm} {p : Program}
  {y m i : Nat}

theorem order (p : Program) (era : Bool) :
    keys p.kind era = prefixFields p era ++ [.year] := by
  unfold prefixFields
  cases p.kind <;> cases era <;> rfl

theorem fields (p : Program) (y m : Nat) :
    TemporalTypes.lookup .calendar (bag p y m) = some (.text (ascii p.calendar.name)) ∧
    TemporalTypes.lookup .year (bag p y m) = some (yearAtom p y) ∧
    TemporalTypes.lookup .month (bag p y m) = some (.int m) := by
  unfold bag
  cases p.kind <;> exact ⟨rfl,rfl,rfl⟩

theorem month_ok (lo : 0 < m) (hi : m ≤ 2^53) :
    convert .month (some (.int m)) = some .proceed := by
  change (m : Int).natAbs ≤ 2^53 at hi
  rw [convert,decide_eq_true hi,ite_eq_left (by rfl)]
  exact ite_eq_right (fun h => Int.not_le.mpr (Int.ofNat_lt.mpr lo) h.2)

theorem prepared_fields (p : Program) (y : Nat) (lo : 0 < m) (hi : m ≤ 2^53) (era : Bool) :
    TemporalTypes.scan (bag p y m) (prefixFields p era) = some .proceed := by
  have ok := month_ok lo hi
  unfold prefixFields bag
  cases p.kind <;> cases era <;> exact (show
    (match convert .month (some (.int m)) with
     | none => none
     | some .range => some TemporalTypes.Stage.range
     | some .proceed => some .proceed) = some .proceed by rw [ok])

inductive IntegerYear (n : Nat) : Atom → Prop where
  | integer : IntegerYear n (.int n)
  | digits (t) : Key.IsArrayIndex (.string t) n → IntegerYear n (.text t)

structure Prepared (w : World S) (i : ObjectId) (p : Program) (y m : Nat) : Prop where
  unbranded : w.internal i = none
  calendar : Seen w i .calendar (some (.text (ascii p.calendar.name)))
  month : Seen w i .month (some (.int m))
  fields : ∀ era, keys p.kind era = prefixFields p era ++ [.year] ∧
    Access w i (bag p y m) (prefixFields p era) .proceed
  year : Seen w i .year (some (yearAtom p y))
  converted : IntegerYear y (yearAtom p y)
  exact : (Number.ofNat y).finiteUnits = some (false,y*2^1074)

theorem prepare (ok : TemporalTypes.Stored r (bag p y m) i w)
    (clean : TemporalTypes.Clean r w) (small : y < Arrays.maxLength)
    (lo : 0 < m) (hi : m ≤ 2^53) : Prepared w i p y m := by
  obtain ⟨calendar,year,month⟩ := fields p y m
  refine ⟨ok.2,calendar ▸ ok.read clean .calendar,month ▸ ok.read clean .month,
    fun era => ⟨order p era,TemporalTypes.access ok clean (prepared_fields p y lo hi era)⟩,
    year ▸ ok.read clean .year,?_,Number.natural_exact (Nat.le_trans (Nat.le_of_lt small) (by decide))⟩
  unfold yearAtom
  split
  · exact .digits _ ((Key.arrayIndex_iff ..).mp (Arrays.indexKey_parses small))
  · exact .integer

end JsProof.Test262.TemporalMonth
