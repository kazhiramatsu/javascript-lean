import Test262TemporalFaultRead
import Test262TemporalFaultBag

/-!
Each trial either supplies the full bag or merges date fields with the
original receiver. No trial can observe the result of a previous one.
The zone provider covers UTC and the fixed offset era in Tokyo only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalFault
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Realm Live)
open TemporalTypes (Part Atom)

def supported (p : Params) (b : Input) :=
  unique b && decide (b.calendar = some p.system) &&
    (match p.kind with
     | .date | .yearMonth => b.zone.isNone && b.hour.isNone
     | .dateTime => b.zone.isNone
     | .zoned => b.zone.isSome) &&
    (b.hour.getD 0 < 24) &&
    (p.kind != .yearMonth || b.fields.day.isNone)

def partialOK (p : Params) (b : Input) :=
  unique b && b.calendar.isNone && b.zone.isNone && b.hour.isNone &&
    (p.kind != .yearMonth || b.fields.day.isNone)

def prepared (p : Params) (b : Input) := b.fields.prepare p.system.eras p.kind

def combined (p : Params) (v : Option DateValue) (b : Input) :=
  match v with
  | none => prepared p b
  | some original => (original.fields p.kind).merge p.system.eras (prepared p b)

def allowed (p : Params) (v : Option DateValue) (b : Input) :=
  unique b && (match v with
    | none => supported p b && decide (b.zone ≠ some .tokyo)
    | some _ => partialOK p b && (prepared p b).supplied)

def Trial.accept (x : Trial) (p : Params) (v : Option DateValue) :=
  allowed p v x.bag &&
    decide (Civil.Fault.diagnose p.system p.kind (combined p v x.bag) x.reject = some x.expected)

def wall (b : Input) : Time := {hour := b.hour.getD 0}

def instant (b : Input) (d : Date) :=
  d.utc (wall b) - ((b.zone.getD .utc).offset : Int) * 3600 * nsPerSecond

def payload (p : Params) (v : DateValue) (b : Input) : Payload :=
  let d := v.place.date v.calendarYear
  match p.kind with
  | .date => .date d
  | .yearMonth => .yearMonth d
  | .dateTime => .dateTime d (wall b)
  | .zoned => .zonedUTC (instant b d)

theorem family (p : Params) (v : DateValue) (b : Input) :
    (payload p v b).family = p.kind.family := by
  unfold payload
  cases p.kind <;> rfl

-- IANA tzdb, asia, Rule Japan and Zone Asia/Tokyo. The final DST
-- transition occurred in 1951. No extrapolation to historical offsets.
def zoneOK (b : Input) (v : DateValue) :=
  let d := v.place.date v.calendarYear
  b.zone != some .tokyo || decide (1970 ≤ d.year ∧ d.year ≤ 2037)

def localDay (b : Input) : Payload → Option Int
  | .zonedUTC n => some ((n + ((b.zone.getD .utc).offset : Int) * 3600 * nsPerSecond) / nsPerDay)
  | x => CalendarYear.dayOf x

def valid (p : Params) (v : DateValue) (b : Input) :=
  (unique b && supported p b) && (zoneOK b v &&
    ((payload p v b).valid &&
      decide (localDay b (payload p v b) = some (v.calendarYear.local v.place.month v.place.day))))

def check (p : Program) : Bool :=
  match p.initial with
  | none => p.trials.all (fun x => x.accept p.params none)
  | some b =>
    match createDate p.params.system p.params.kind b.fields with
    | none => false
    | some v => valid p.params v b && p.trials.all (fun x => x.accept p.params (some v))

end JsProof.Test262.TemporalFault
