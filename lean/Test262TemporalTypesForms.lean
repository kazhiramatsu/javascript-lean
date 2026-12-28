import Test262TemporalTypesClock

/-!
Classify the arguments that precede the options value. Only ISO
calendars and UTC zones occur in the constructed operands. Each site
has one option parameter and one family of conversion algorithms.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalInvalid (appropriate)
open TemporalConstruct (Input)

inductive Form where
  | none
  | instanceArg (input : Input)
  | text (x : Text)
  | fields (xs : Bag)
  | pair (one two : Bag)
  deriving Lean.ToExpr

def parameter (s : Site) : Options.Parameter :=
  match s.op with
  | .round => .roundTo
  | .total => .totalOf
  | _ => .optional

def single (op : TemporalInvalid.Op) : Bool :=
  match op with
  | .round | .total | .stringify => true
  | _ => false

def difference : TemporalInvalid.Op → Bool
  | .since | .until => true
  | _ => false

def dates : Family → Bool
  | .yearMonth | .date | .dateTime | .zonedDateTime => true
  | _ => false

def calendarOrTime (f : Family) := dates f || decide (f = .monthDay ∨ f = .time)

def arithmetic (s : Site) :=
  dates s.family && decide (s.op = .add ∨ s.op = .subtract)

def fromBranded (target other : Family) : Bool :=
  calendarOrTime target &&
    (decide (target = other) ||
      match target, other with
      | .date, .zonedDateTime | .date, .dateTime | .time, .zonedDateTime | .time, .dateTime
      | .dateTime, .zonedDateTime | .dateTime, .date => true
      | _,_ => false)

/-- This classification says how far conversion gets. An unsupported
    conversion has no verdict and cannot justify either exception. -/
def prepare (s : Site) : Form → Option Stage
  | .none => if single s.op then some .proceed else none
  | .instanceArg x =>
    if appropriate x.family x && ((difference s.op && decide (x.family = s.family)) ||
        (decide (s.op = .fromString) && fromBranded s.family x.family))
    then some .proceed else none
  | .text x =>
    if s.op = .toZonedDateTime ∧ s.family = .dateTime ∧ x = ascii "UTC" then some .proceed
    else if s.op = .fromString ∧ invalid s x = true then some .range else none
  | .fields xs =>
    if arithmetic s then
      if validDuration xs (decide (s.op = .subtract)) then some .proceed else none
    else if (s.op = .fromString ∨ s.op = .withFields) ∧ calendarOrTime s.family = true ∧
        represents xs (decide (s.op = .withFields)) s.family = true then
      scan xs (order (decide (s.op = .withFields)) s.family)
    else none
  | .pair a b =>
    if s.op = .compare ∧ s.family = .duration ∧
        validDuration a false = true ∧ validDuration b false = true
    then some .proceed else none

def stageError : Stage → Fault
  | .range => .range
  | .proceed => .type

structure Attempt where
  input : Form
  fault : Fault
  deriving Lean.ToExpr

def Attempt.ok (s : Site) (a : Attempt) :=
  (prepare s a.input).any (fun stage => decide (stageError stage = a.fault))

theorem stage {s a} (ok : Attempt.ok s a = true) :
    ∃ v, prepare s a.input = some v ∧ stageError v = a.fault := by
  rw [Attempt.ok] at ok
  cases found : prepare s a.input with
  | none => rw [found] at ok; cases ok
  | some out => rw [found] at ok; exact ⟨_,rfl,of_decide_eq_true ok⟩

end JsProof.Test262.TemporalTypes
