import Test262TemporalInfinity

/-!
CalendarExtraFields is implementation-defined. This profile assumes a
realm with the Gregorian calendar and its era and eraYear fields. The
constructor's ISO slots are computed from numeric fields and UTC. Its
calendar tag is recorded separately. No Gregorian date arithmetic is
needed along a path that throws on the era year.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEra
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open TemporalInvalid (Site Fixture)
open TemporalTypes (Part Bag)
open GeneratorMeta (ascii)
open Values (Text)

def gregory := ascii "gregory"

def tagged : List Literal → Bool
  | [] => false
  | [.text id] => decide (id = gregory)
  | [_] => false
  | _::y::ys => tagged (y::ys)

theorem original {args : List Literal} (ok : tagged args = true) :
    args = args.dropLast ++ [.text gregory] := by
  induction args with
  | nil => cases ok
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | text id =>
        have eq : id = gregory := of_decide_eq_true ok
        cases eq
        rfl
      | _ => cases ok
    | cons y ys =>
      rw [tagged] at ok
      have tail := ih ok
      exact congrArg (x :: ·) tail

/-- Position of the calendar argument. A MonthDay or YearMonth input
ends here, hence its implicit reference year or reference day. -/
def slot : Family → Option Nat
  | .yearMonth | .monthDay | .zonedDateTime => some 2
  | .date => some 3
  | .dateTime => some 9
  | _ => none

def isoSlots (b : Fixture) : Fixture :=
  {b with input := {b.input with args := b.input.args.dropLast}}

def constructed (b : Fixture) :=
  tagged b.input.args && decide (slot b.input.family = some (isoSlots b).input.args.length) &&
    (isoSlots b).input.evaluate.isSome

structure Gregorian (b : Fixture) : Prop where
  args : b.input.args = (isoSlots b).input.args ++ [.text gregory]
  position : slot b.input.family = some (isoSlots b).input.args.length
  fields : ∃ v, (isoSlots b).input.evaluate = some v ∧ (isoSlots b).input.Valid v

theorem constructorOK {b : Fixture} (ok : constructed b = true) : Gregorian b := by
  rw [constructed,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨original ok.1.1,of_decide_eq_true ok.1.2,?_⟩
  cases hit : (isoSlots b).input.evaluate with
  | none =>
    have y := ok.2
    rw [hit] at y
    cases y
  | some v => exact ⟨v,rfl,TemporalConstruct.valid hit⟩

structure Program where
  site : Site
  binding : Option Fixture
  base : Option Bag
  overflow : List Text
  deriving Lean.ToExpr

def Program.point (p : Program) : TemporalInfinity.Program :=
  ⟨p.site,p.binding.map isoSlots,p.base,false,[.eraYear],p.overflow,true⟩

def Program.route (p : Program) :=
  if p.site.family = .monthDay then
    decide (p.site.op = .equals ∨ p.site.op = .toPlainDate)
  else
    TemporalTypes.dates p.site.family && decide (p.site.op = .fromString ∨
      p.site.op = .compare ∨ p.site.op = .equals ∨ p.site.op = .since ∨ p.site.op = .until)

def named (xs : Bag) (k : Part) (id : Text) :=
  match TemporalTypes.lookup k xs with
  | some (.text s) => decide (s = id)
  | _ => false

def check (p : Program) :=
  p.route && (p.binding.map constructed).getD true &&
    (if p.site.op = .toPlainDate then true else named p.point.values .calendar gregory) &&
    named p.point.values .era (ascii "ad") && TemporalInfinity.check p.point

end JsProof.Test262.TemporalEra
