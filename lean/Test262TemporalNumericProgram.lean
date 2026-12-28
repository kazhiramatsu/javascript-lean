import Test262TemporalCalendar
import ObjectTemporalLike

/-!
Map the argument position to a concrete Temporal operation.
The route for PlainDate.toZonedDateTime starts after the UTC field
has been resolved. Instant conversion is deliberately separate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalNumeric
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)

def target : Family → Option Like.Target
  | .date => some .date
  | .dateTime => some .dateTime
  | .monthDay => some .monthDay
  | .yearMonth => some .yearMonth
  | .time => some .time
  | .zonedDateTime => some .zonedDateTime
  | _ => none

def route (s : Site) : Option Like.Route :=
  match s.op,s.family with
  | .toZonedDateTime,.date | .withPlainTime,.zonedDateTime => some .startOfDay
  | .toPlainDateTime,.date | .withPlainTime,.dateTime => some .midnight
  | .fromString,_ | .compare,_ | .equals,_ | .since,_ | .until,_ =>
    (target s.family).map Like.Route.required
  | _,_ => none

def legal (s : Site) (b : Option Fixture) : Attempt → Bool
  | .plainTimeBag => Attempt.admitted s b .plainTimeBag
  | a => TemporalCalendar.legal s b a

def number (x : Number) : V := .primitive (.number x)

structure Program where
  site : Site
  binding : Option Fixture
  outer : Option Number
  numbers : List Number
  attempts : List Attempt
  deriving Lean.ToExpr

def check (p : Program) :=
  p.site.target.admitted && (route p.site).isSome &&
    TemporalInvalid.prepared p.site p.binding &&
    decide (p.numbers.length ≤ Arrays.maxLength) && !p.numbers.isEmpty &&
    !p.attempts.isEmpty && p.attempts.all (legal p.site p.binding)

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  routeOK : ∃ k, route p.site = some k
  setup : TemporalInvalid.prepared p.site p.binding = true
  small : p.numbers.length ≤ Arrays.maxLength
  inputs : p.numbers.isEmpty = false
  calls : p.attempts.isEmpty = false
  admitted : ∀ a, a ∈ p.attempts → legal p.site p.binding a = true

theorem checked {p : Program} (h : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨listed,ok⟩,setup⟩,small⟩,inputs⟩,calls⟩,admitted⟩ := h
  refine ⟨TemporalBuiltin.listed listed,?_,setup,small,inputs,calls,
    (Values.checked_all _ _).mp admitted⟩
  cases hit : route p.site with
  | none => rw [hit] at ok; cases ok
  | some k => exact ⟨k,rfl⟩

end JsProof.Test262.TemporalNumeric
