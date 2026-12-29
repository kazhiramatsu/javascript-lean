import Test262TemporalYearRealm

/-!
Creation and reads for the fields actually passed to from. Store keys in
reverse initialization order. The extra era fields are absent, so both
host choices for CalendarExtraFields give the same result. The time of
day is 12:34 when specified and midnight when both fields are absent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.TemporalYear
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key ascii)
open TemporalTypes (Part Bag Access convert)

def tailKeys : CalendarYear.Kind → Bag
  | .date => [(.day,.int 1)]
  | .yearMonth => []
  | .dateTime => [(.minute,.int 34),(.hour,.int 12),(.day,.int 1)]
  | .zoned => [(.timeZone,.text (ascii "UTC")),(.minute,.int 34),(.hour,.int 12),(.day,.int 1)]

def implicitKeys : CalendarYear.Kind → Bag
  | .date | .dateTime => [(.day,.int 1)]
  | .yearMonth => []
  | .zoned => [(.timeZone,.text (ascii "UTC")),(.day,.int 1)]

def bag (p : Program) (y : Nat) : Bag :=
  if p.calendar.compact then
    [(.calendar,.text (ascii p.calendar.name))] ++ implicitKeys p.kind ++
      [(.month,.int 1),(.year,.int y)]
  else tailKeys p.kind ++ [(.calendar,.text (ascii p.calendar.name)),(.month,.int 1),(.year,.int y)]

def extra (era : Bool) : List Part := if era then [.era,.eraYear] else []

def keys (k : CalendarYear.Kind) (era : Bool) : List Part :=
  let xs := TemporalTypes.fields false k.family
  if k = .yearMonth then extra era ++ xs
  else .day :: (extra era ++ xs.drop 1)

theorem plain (k : CalendarYear.Kind) : keys k false = TemporalTypes.fields false k.family := by
  cases k <;> rfl

theorem calendar (p : Program) (y : Nat) :
    TemporalTypes.lookup .calendar (bag p y) = some (.text (ascii p.calendar.name)) := by
  unfold bag
  cases p.calendar.compact <;> cases p.kind <;> rfl

theorem numbers (p : Program) (y : Nat) :
    TemporalTypes.lookup .year (bag p y) = some (.int y) ∧ TemporalTypes.lookup .month (bag p y) = some (.int 1) := by
  unfold bag
  cases p.calendar.compact <;> cases p.kind <;> exact ⟨rfl,rfl⟩

theorem finite {y : Nat} (hy : y ≤ 2^53) :
    convert .year (some (.int y)) = some .proceed := by
  change (y : Int).natAbs ≤ 2^53 at hy
  rw [convert,decide_eq_true hy,ite_eq_left (by rfl)]
  exact ite_eq_right (fun h => by cases h.1 <;> contradiction)

theorem ordered (p : Program) {y : Nat} (hy : y ≤ 2^53) (era : Bool) :
    TemporalTypes.scan (bag p y) (keys p.kind era) = some .proceed := by
  have last : TemporalTypes.scan [(.year,.int y)] [.year] = some .proceed := by
    rw [TemporalTypes.scan,show TemporalTypes.lookup .year [(.year,.int y)] = some (.int y) from rfl,finite hy];rfl
  unfold bag
  cases p.calendar.compact <;> cases p.kind <;> cases era <;> exact last

variable {S : Type} {w : World S} {r : Realm} {p : Program} {y i : Nat}

structure Prepared (w : World S) (i : ObjectId) (p : Program) (y : Nat) : Prop where
  unbranded : w.internal i = none
  calendar : TemporalTypes.Seen w i .calendar (some (.text (ascii p.calendar.name)))
  fields : ∀ era, Access w i (bag p y) (keys p.kind era) .proceed
  year : TemporalTypes.Seen w i .year (some (.int y))
  month : TemporalTypes.Seen w i .month (some (.int 1))

theorem prepared (ok : TemporalTypes.Stored r.base (bag p y) i w)
    (clean : TemporalTypes.Clean r.base w) (hy : y ≤ 2^53) : Prepared w i p y :=
  ⟨ok.2,calendar p y ▸ ok.read clean .calendar,fun era =>
    TemporalTypes.access ok clean (ordered p hy era),
    (numbers p y).1 ▸ ok.read clean .year,(numbers p y).2 ▸ ok.read clean .month⟩

end JsProof.Test262.TemporalYear
