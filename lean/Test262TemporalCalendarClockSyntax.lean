import Test262TemporalCalendarInput
import Test262TemporalFactoryOptionFields

/-!
A field bag supplies one receiver for a list of calendar strings.
Read its keys in PrepareCalendarFields order. Preserve the receiver's
brand and all fields as the callback changes only the calendar.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarClock
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendarInput (Route Intrinsics Context)
open TemporalTypes (Bag Clean order scan)
open TemporalFactoryOption (FromFields fields)
open Objects.Temporal.CalendarInput (usesISO)

structure Program where
  tests : List Text
  family : Family
  bag : Bag
  deriving Lean.ToExpr

def dateArgs (d : Date) : List Literal := [.integer d.year,.integer d.month,.integer d.day]

def timeArgs (t : Time) : List Literal :=
  [.integer t.hour,.integer t.minute,.integer t.second,.integer t.millisecond,
   .integer t.microsecond,.integer t.nanosecond]

/-- Recover the primitive argument list for the common method model.
    Allocation uses the fields from the object, never this list. -/
def normalized : Payload → List Literal
  | .date d => dateArgs d
  | .dateTime d t => dateArgs d ++ timeArgs t
  | .zonedUTC n => [.big n,.text (ascii "UTC")]
  | _ => []

def route (p : Program) : Route :=
  .instanceCall ⟨p.family,(fields p.family p.bag).toList.flatMap normalized⟩

def target (p : Program) : TemporalBuiltin.Target := .method p.family.name false "from"

def check (p : Program) :=
  (target p).admitted && TemporalFuture.check (route p).site &&
  TemporalGetter.registered "calendarId" (TemporalAPI.getters p.family.name) &&
  decide (scan p.bag (order false p.family) = some .proceed) &&
  ((fields p.family p.bag).any fun v => decide (v.family = p.family)) &&
  !p.tests.isEmpty && decide (p.tests.length ≤ Arrays.maxLength) && p.tests.all (usesISO true)

structure Checked (p : Program) : Prop where
  api : (target p).Listed
  method : TemporalFuture.Checked (route p).site
  id : "calendarId" ∈ TemporalAPI.getters p.family.name
  reads : scan p.bag (order false p.family) = some .proceed
  value : ∃ v, fields p.family p.bag = some v ∧ FromFields p.bag p.family v ∧ v.family = p.family
  nonempty : p.tests.isEmpty = false
  small : p.tests.length ≤ Arrays.maxLength
  all : ∀ s, s ∈ p.tests → usesISO true s = true

theorem checked {p : Program} (ok : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨api,method⟩,id⟩,reads⟩,someValue⟩,samples⟩,small⟩,all⟩ := ok
  refine ⟨TemporalBuiltin.listed api,TemporalFuture.checked method,TemporalGetter.member id,
    reads,?_,samples,small,(Values.checked_all _ _).mp all⟩
  cases h : fields p.family p.bag with
  | none => rw [h] at someValue; cases someValue
  | some v =>
    rw [h] at someValue
    exact ⟨v,rfl,TemporalFactoryOption.record h,of_decide_eq_true someValue⟩

end JsProof.Test262.TemporalCalendarClock
