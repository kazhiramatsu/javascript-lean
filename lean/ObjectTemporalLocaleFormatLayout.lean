import ObjectTemporalCalendarId
import ObjectTemporalRenderISO

/-!
DateTimeFormat projections for empty and style-only requests and
the explicit UTC component list. A ZonedDateTime contributes its own
time zone and formats an Instant. Conflicting styles fail before any
implementation-dependent pattern data are used.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.LocaleFormat
open Values (Number Text)
open Options (ascii)

inductive Language where
  | system | english | gregorianEnglish
  deriving DecidableEq, Lean.ToExpr

inductive Zone where
  | host | utc
  deriving DecidableEq, Lean.ToExpr

inductive Part where
  | year | month | day | hour | minute | second | shortZone
  | shortWeekday | shortEra | shortPeriod | fractionalThree
  deriving DecidableEq, Lean.ToExpr

inductive Style where
  | short | full
  deriving DecidableEq, Lean.ToExpr

inductive Layout where
  | components (fields : List Part)
  | styles (date time : Option Style)
  deriving DecidableEq, Lean.ToExpr

def date : List Part := [.year,.month,.day]
def time : List Part := [.hour,.minute,.second]

def fields (zoned : Bool) : Family → List Part
  | .date => date
  | .time => time
  | .monthDay => [.month,.day]
  | .yearMonth => [.year,.month]
  | .dateTime => date ++ time
  | .instant | .zonedDateTime => date ++ time ++ (if zoned then [.shortZone] else [])
  | .duration => []

def dateOnly : Family → Bool
  | .date | .monthDay | .yearMonth => true
  | _ => false

structure Options where
  iso : Bool := false
  zone : Option Zone := none
  dateStyle : Option Style := none
  timeStyle : Option Style := none
  components : List Part := []
  deriving DecidableEq, Lean.ToExpr

def hasStyle (b : Options) := b.dateStyle.isSome || b.timeStyle.isSome

def conflict (f : Family) (b : Options) : Bool :=
  (decide (f = .zonedDateTime) && b.zone.isSome) ||
  (dateOnly f && b.timeStyle.isSome) || (decide (f = .time) && b.dateStyle.isSome) ||
  (hasStyle b && !b.components.isEmpty)

def layout (zoned : Bool) (f : Family) (b : Options) : Layout :=
  if hasStyle b then .styles b.dateStyle b.timeStyle
  else if b.components.isEmpty then .components (fields zoned f)
  else .components b.components

structure Request where
  locale : Language
  iso : Bool
  zone : Zone
  layout : Layout
  deriving DecidableEq, Lean.ToExpr

def create (f : Family) (loc : Language) (b : Options) : Option Request :=
  if conflict f b then none else
  let zoned := decide (f = .zonedDateTime)
  let zone := if zoned then Zone.utc else b.zone.getD .host
  some ⟨loc,b.iso,zone,layout zoned f b⟩

def target : Payload → Payload
  | .zonedUTC ns => .instant ns
  | v => v

def explicitUTC : Options :=
  {zone := some .utc, components := [.year,.month,.day,.hour,.minute,.second,.shortZone]}

theorem default_zone (loc : Language) :
    create .zonedDateTime loc {} = create .instant loc explicitUTC := rfl

theorem incompatible (f : Family) (b : Options) (loc : Language) :
    create f loc b = none ↔ conflict f b = true := by
  unfold create
  cases conflict f b <;> simp

theorem fields_when_plain (loc : Language) (f : Family) (plain : f ≠ .zonedDateTime) :
    create f loc {} = some ⟨loc,false,.host,.components (fields false f)⟩ := by
  cases f <;> first | rfl | exact False.elim (plain rfl)

end JsProof.Objects.Temporal.LocaleFormat
