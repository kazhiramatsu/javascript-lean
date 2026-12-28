import ObjectTemporalObservation
import Test262TemporalConstruct

/-!
Observations of the pinned temporalHelpers.js in the ISO calendar.
The model compares all default-argument fields, including the canonical
reference year and day. The helper's string formatting and diagnostics
are projected to these observations. The native run loads the full
hash-pinned helper separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHelpers
open Objects Objects.Temporal
open Values (Text)
open TemporalConstruct (Literal)
open GeneratorMeta (ascii)

deriving instance DecidableEq for Literal

def monthCode (m : Nat) : Text := [77,48 + m/10,48 + m%10]

def dateFields (d : Date) : List Literal :=
  [.integer d.year,.integer d.month,.text (monthCode d.month),.integer d.day]

def timeFields (t : Time) : List Literal :=
  [.integer t.hour,.integer t.minute,.integer t.second,
   .integer t.millisecond,.integer t.microsecond,.integer t.nanosecond]

inductive Helper where
  | date | dateTime | time | monthDay | yearMonth | duration
  deriving Repr, DecidableEq, Lean.ToExpr

def Helper.name : Helper → String
  | .date => "assertPlainDate"
  | .dateTime => "assertPlainDateTime"
  | .time => "assertPlainTime"
  | .monthDay => "assertPlainMonthDay"
  | .yearMonth => "assertPlainYearMonth"
  | .duration => "assertDuration"

def Helper.arity : Helper → Nat
  | .date => 4
  | .dateTime | .duration => 10
  | .time => 6
  | .monthDay => 2
  | .yearMonth => 3

def Helper.family : Helper → Family
  | .date => .date
  | .dateTime => .dateTime
  | .time => .time
  | .monthDay => .monthDay
  | .yearMonth => .yearMonth
  | .duration => .duration

def observe : Payload → Option (Helper × List Literal)
  | .date d => some (.date,dateFields d)
  | .dateTime d t => some (.dateTime,dateFields d ++ timeFields t)
  | .time t => some (.time,timeFields t)
  | .monthDay d =>
    if d.year = 1972 then some (.monthDay,[.text (monthCode d.month),.integer d.day])
    else none
  | .yearMonth d =>
    if d.day = 1 then some (.yearMonth,[.integer d.year,.integer d.month,.text (monthCode d.month)])
    else none
  | .duration d => some (.duration,d.fields.map Literal.integer)
  | _ => none

variable {v : Payload} {h : Helper} {xs : List Literal}

theorem observed (hit : observe v = some (h,xs)) :
    v.family = h.family ∧ xs.length = h.arity := by
  cases v <;> simp only [observe] at hit <;>
    first | (cases hit <;> exact ⟨rfl,rfl⟩) | (split at hit <;> cases hit <;> exact ⟨rfl,rfl⟩)

def check (v : Payload) (h : Helper) (xs : List Literal) : Bool :=
  xs.all Literal.safe && decide (observe v = some (h,xs))

structure Matches (v : Payload) (h : Helper) (xs : List Literal) : Prop where
  family : v.family = h.family
  arity : xs.length = h.arity
  exactNumbers : ∀ x, x ∈ xs → x.Exact
  fields : observe v = some (h,xs)

theorem matches_check (ok : check v h xs = true) : Matches v h xs := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have shape := observed ok.2
  exact ⟨shape.1,shape.2,TemporalConstruct.exact_args ok.1,ok.2⟩

theorem unique {other ys} (x : Matches v h xs) (y : Matches v other ys) :
    h = other ∧ xs = ys := Prod.mk.inj (Option.some.inj (x.fields.symm.trans y.fields))

theorem duration_result {d : Duration} (ok : Matches (.duration d) .duration xs) :
    xs = d.fields.map Literal.integer := by
  have hit := ok.fields
  rw [observe] at hit
  exact (Prod.mk.inj (Option.some.inj hit)).2.symm

theorem referenceYear {d : Date} (ok : Matches (.monthDay d) .monthDay xs) : d.year = 1972 := by
  have hit := ok.fields
  rw [observe] at hit
  split at hit
  · assumption
  · cases hit

theorem referenceDay {d : Date} (ok : Matches (.yearMonth d) .yearMonth xs) : d.day = 1 := by
  have hit := ok.fields
  rw [observe] at hit
  split at hit
  · assumption
  · cases hit

end JsProof.Test262.TemporalHelpers
