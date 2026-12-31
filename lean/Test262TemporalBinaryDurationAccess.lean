import ObjectTemporalBinaryDurationArithmetic
import Test262TemporalDurationLimit
import Test262TemporalDurationOrder

/-!
ToTemporalPartialDurationRecord and ToTemporalDuration on a two- or three-member data literal.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {r : Realm} {i j k fn : ObjectId}
  {a : Bag} {d b : Duration} {x y : V} {strict sub : Bool} {s : Text}

def fields (a : Bag) : Fields :=
  [("microseconds",.integer a.microseconds),("milliseconds",.integer a.milliseconds)] ++
    match a.seconds with
    | none => []
    | some n => [("seconds",.integer n)]

def input (a : Bag) : Argument := .fresh (.literal (fields a))

/-- Each Get is on the supplied object itself. The two subsecond fields
    are read in reverse source order. Absent seconds default to zero. -/
structure Reads (w : World S) (j : ObjectId) (a : Bag) (d : Duration) : Prop where
  days : ReadAt w j .days none
  hours : ReadAt w j .hours none
  microseconds : ReadAt w j .microseconds (some (.integer a.microseconds))
  micro : Resolution.Captured a.microseconds d.microseconds
  milliseconds : ReadAt w j .milliseconds (some (.integer a.milliseconds))
  milli : Resolution.Captured a.milliseconds d.milliseconds
  minutes : ReadAt w j .minutes none
  months : ReadAt w j .months none
  nanoseconds : ReadAt w j .nanoseconds none
  seconds : ReadAt w j .seconds (a.seconds.map TemporalDurationReject.Scalar.integer)
  second : Resolution.Captured (a.seconds.getD 0) d.seconds
  weeks : ReadAt w j .weeks none
  years : ReadAt w j .years none
  duration : Converted a d

theorem reads (pre : Pristine r fn w) (obj : Prepared r fn w (input a) x)
    (ok : Converted a d) : ∃ j, x = .object j ∧ Reads w j a d := by
  unfold input at obj
  cases obj with
  | @object _ j h =>
    have get := TemporalDurationReject.read h pre
    rcases a with ⟨_ | sec,ms,us⟩
    all_goals
      exact ⟨j,rfl,get .days,get .hours,get .microseconds,ok.microseconds,
        get .milliseconds,ok.milliseconds,get .minutes,get .months,get .nanoseconds,
        get .seconds,ok.seconds,get .weeks,get .years,ok⟩

end JsProof.Test262.TemporalBinaryDuration
