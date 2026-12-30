import Test262TemporalLunarReverseRead

/-!
Compare the years field using strict numeric equality. A zero value
skips the monthCode getter and suffix search. Otherwise use the String
endsWith rule at its default position. The true branch subtracts an
independent month bag from the original date.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarReverse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLunarDelta (Row table allowed room bag payload Built build Live family)

def noYears (x : Row) :=
  (Number.ofInt x.amount.duration.years).strictEqual (Number.ofInt 0)

def code (q : Program) (v : DateValue) := ascii (v.read q.system .date).monthCode

def leap (q : Program) (v : DateValue) :=
  Strings.Search.ending (code q v) (ascii "L") (code q v).length

def correct (q : Program) (x : Row) (v : DateValue) :=
  if noYears x then false else !leap q v

def adjustment (q : Program) : Amount := {months := q.months}

def shift (q : Program) (v : DateValue) (amount : Amount) (sub : Bool) : Option DateValue := do
  let .normal b ← Shift.perform q.system .date v amount sub false | none
  return b

def expected (q : Program) (x : Row) (a b : DateValue) : Option DateValue :=
  if correct q x b then shift q a (adjustment q) true else some a

inductive Guarded (q : Program) (x : Row) (b : DateValue) : Bool → Prop where
  | skipped (zero : noYears x) : Guarded q x b false
  | called (nonzero : noYears x = false)
      (field : decode q.system .date b.place.year (payload .date b) = some (b.read q.system .date))
      (suffix : Strings.Search.position .endsWith (code q b) (ascii "L") .undef =
        .done (.flag (leap q b))) : Guarded q x b (!leap q b)

variable {q : Program} {x : Row} {a b c d : DateValue} {duration : Amount}

theorem branch (valid : Shift.Valid q.system .date b) :
    Guarded q x b (correct q x b) := by
  unfold correct
  cases h : noYears x with
  | true => exact .skipped h
  | false => exact .called h valid.read.1 (Strings.Search.skip_ends ..)

theorem shifted {sub : Bool} (input : Shift.Valid q.system .date a)
    (ok : shift q a duration sub = some b) :
    Shift.Applied q.system .date a duration sub false (.normal b) := by
  unfold shift at ok
  cases h : Shift.perform q.system .date a duration sub false with
  | none => rw [h] at ok; cases ok
  | some z =>
    rw [h] at ok
    cases z with
    | rangeError => cases ok
    | normal z => cases ok; exact Shift.applied input h

def Expected (q : Program) (x : Row) (a b d : DateValue) :=
  if correct q x b then Shift.Applied q.system .date a (adjustment q) true false (.normal d)
  else d = a

theorem selected (valid : Shift.Valid q.system .date a) (ok : expected q x a b = some d) :
    Expected q x a b d := by
  unfold expected at ok
  unfold Expected
  split
  · next h => rw [ite_eq_left h] at ok; exact shifted valid ok
  · next h => rw [ite_eq_right h] at ok; cases ok; rfl

theorem Expected.valid (chosen : Expected q x a b d) (valid : Shift.Valid q.system .date a) :
    Shift.Valid q.system .date d := by
  unfold Expected at chosen
  split at chosen
  · exact chosen.kept
  · exact chosen.symm ▸ valid

end JsProof.Test262.TemporalLunarReverse
