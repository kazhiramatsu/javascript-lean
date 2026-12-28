import ObjectTemporalBalanceLaws
import ObjectTemporalOptions

/-!
Temporal rounding on exact integer coordinates. This implements the
nine signed rounding modes without floating-point division. The lower
index for exact times is the floor even before 1970. Signed durations
first take the magnitude and restore the sign only after rounding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

inductive Mode where
  | ceil | floor | expand | trunc | halfCeil | halfFloor | halfExpand | halfTrunc | halfEven
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.name : Mode → String
  | .ceil => "ceil"
  | .floor => "floor"
  | .expand => "expand"
  | .trunc => "trunc"
  | .halfCeil => "halfCeil"
  | .halfFloor => "halfFloor"
  | .halfExpand => "halfExpand"
  | .halfTrunc => "halfTrunc"
  | .halfEven => "halfEven"

def modes : List Mode :=
  [.ceil,.floor,.expand,.trunc,.halfCeil,.halfFloor,.halfExpand,.halfTrunc,.halfEven]

def readMode (x : Text) := modes.find? (fun m => x == ascii m.name)

theorem readable (m : Mode) :
    readMode (ascii m.name) = some m ∧
    Options.read false (ascii m.name) .roundingMode = .next := by
  cases m <;> decide

inductive Rule where
  | down | up | nearDown | nearUp | nearEven
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.unsigned (m : Mode) (negative : Bool) : Rule :=
  match m with
  | .ceil => if negative then .down else .up
  | .floor => if negative then .up else .down
  | .expand => .up
  | .trunc => .down
  | .halfCeil => if negative then .nearDown else .nearUp
  | .halfFloor => if negative then .nearUp else .nearDown
  | .halfExpand => .nearUp
  | .halfTrunc => .nearDown
  | .halfEven => .nearEven

def Mode.reverse : Mode → Mode
  | .ceil => .floor
  | .floor => .ceil
  | .halfCeil => .halfFloor
  | .halfFloor => .halfCeil
  | m => m

theorem reversed (m : Mode) (b : Bool) :
    m.reverse.unsigned b = m.unsigned (!b) := by cases m <;> cases b <;> rfl

/-- Distances to consecutive multiples of the same positive increment.
    Equality at the lower endpoint takes precedence over any direction. -/
def Rule.choose (r : Rule) (q a b : Int) : Int :=
  if a = 0 then q else
  match r with
  | .down => q
  | .up => q + 1
  | .nearDown => if b < a then q + 1 else q
  | .nearUp => if a < b then q else q + 1
  | .nearEven => if a < b then q else if b < a then q + 1 else
    if q % 2 = 0 then q else q + 1

def rounded (r : Rule) (x k : Int) : Int :=
  let rem := x % k
  r.choose (x / k) rem (k - rem) * k

def signed (m : Mode) (x k : Int) : Int :=
  if x < 0 then -rounded (m.unsigned true) (-x) k else rounded (m.unsigned false) x k

def instant (m : Mode) (x k : Int) := rounded (m.unsigned false) x k

def step : Measure → Option Int
  | .day => some nsPerDay
  | .hour => some ISO.Bounds.nsHour
  | .minute => some (60 * nsPerSecond)
  | .second => some nsPerSecond
  | .millisecond => some 1000000
  | .microsecond => some 1000
  | .nanosecond => some 1
  | _ => none

theorem step_pos {u n} (ok : step u = some n) : 0 < n := by
  cases u <;> cases ok <;> decide

end JsProof.Objects.Temporal.Rounding
