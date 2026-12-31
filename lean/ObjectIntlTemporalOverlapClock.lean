import ObjectIntlTemporalOverlapPlan
import ObjectDateInstant
import ObjectIntlDateCollapse

/-!
One post-epoch Date converted to BigInt, then nanoseconds. Relate
its UTC instant to a Vancouver wall clock under one explicit offset
assumption. Plain values omit unrelated fields. Their reference dates
need not match the date of the instant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalOverlap
open Dates (Epoch Parts)
open Temporal (Payload)
abbrev Subject := TemporalEra.Kind

def millis : Int := 1726773817847
def scale : Int := 1000000
def total : Int := millis * scale
def offset : Int := -7 * 3600000
def localTime : Parts := ⟨2024,8,19,12,23,37,847⟩
def utcTime : Parts := {localTime with hour:=19}

def value : Subject → Payload
  | .instant => .instant total
  | .plain .dateTime => .dateTime ⟨2024,9,19⟩ {hour:=12,minute:=23,second:=37,millisecond:=847}
  | .plain .time => .time {hour:=12,minute:=23,second:=37,millisecond:=847}
  | .plain .date => .date ⟨2024,9,19⟩
  | .plain .yearMonth => .yearMonth ⟨2024,9,1⟩
  | .plain .monthDay => .monthDay ⟨1972,9,19⟩

def atTime (k : Subject) : Parts :=
  match k with
  | .instant | .plain .dateTime => localTime
  | .plain .date => {year:=2024,month:=8,day:=19,hour:=12}
  | .plain .yearMonth => {year:=2024,month:=8,hour:=12}
  | .plain .monthDay => {year:=1972,month:=8,day:=19,hour:=12}
  | .plain .time => {localTime with year:=1970,month:=0,day:=1}

def field (p : Parts) : DateConflict.Field → Int
  | .year => p.year
  | .month => p.month + 1
  | .day => p.day
  | .hour => p.hour
  | .minute => p.minute
  | .second => p.second
  | .period => p.hour / 12
  | .zone => offset
  | .digits => p.ms
  | .era => if p.year > 0 then 1 else 0
  | .weekday => (p.makeDay + 4) % 7

def stamp (p : Parts) (a : Plan) := a.fields.map (field p)

theorem aligned {k s} {a : Plan} (ok : project s k = some a) :
    stamp (atTime k) a = stamp localTime a := by
  cases k with
  | instant => rfl
  | plain shape =>
    cases s <;> cases shape <;> first | rfl | (change some _ = some a at ok;cases ok;rfl) |
      (change none = some a at ok;cases ok)

theorem dateInput : Dates.Construct (.millis millis) (.finite millis) ∧
    (Epoch.finite millis).Valid := Dates.construct rfl

theorem converted : Dates.Instant.big (.ofInt millis) = some millis ∧
    Dates.Instant.decode (.finite millis) = some total :=
  Dates.Instant.converted dateInput.2

theorem clocks : DatePrimitive.millis utcTime = millis ∧
    DatePrimitive.millis localTime = millis + offset ∧ total / scale = millis :=
  ⟨rfl,rfl,rfl⟩

def ZoneFits (zone : Int → Int) := zone millis = offset

theorem localized {zone} (fits : ZoneFits zone) :
    total / scale + zone (total / scale) = DatePrimitive.millis localTime := by
  rw [clocks.2.2,clocks.2.1,fits]

theorem sameRange (p : DateCollapse.Policy) (k : Subject) :
    DateCollapse.collapses p (atTime k) (atTime k) = true := DateCollapse.self p _

end JsProof.Objects.Intl.TemporalOverlap
