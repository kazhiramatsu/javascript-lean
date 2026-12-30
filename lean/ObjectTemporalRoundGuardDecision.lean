import ObjectTemporalRoundGuardLimit

/-!
GetRoundingIncrementOption converts the binary64 value before the
mode and required unit are examined. Keep each point of failure and
the successful choice of quantum explicit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RoundGuard
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode step)

structure Fields where
  amount : Option Number := none
  mode : Option Text := none
  smallest : Option Text := none
  deriving Lean.ToExpr, Repr

def Fields.number (x : Fields) := x.amount

def Fields.direction (x : Fields) : Option Mode :=
  match x.mode with
  | none => some .halfExpand
  | some value => Rounding.readMode value

def Fields.unit (x : Fields) := x.smallest.bind Options.unitName

inductive Problem where
  | increment | mode | missing | unit | family | divides
  deriving Lean.ToExpr, Repr, DecidableEq

structure Settings where
  mode : Mode
  unit : Measure
  amount : Nat
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Decision where
  | reject (why : Problem)
  | ready (settings : Settings)
  deriving Lean.ToExpr, Repr, DecidableEq

def decideBag (f : Family) (x : Fields) : Decision :=
  match Increment.read x.number with
  | none => .reject .increment
  | some n =>
    match x.direction with
    | none => .reject .mode
    | some mode =>
      match x.unit with
      | none => if x.smallest.isNone then .reject .missing else .reject .unit
      | some u =>
        match limit f u with
        | none => .reject .family
        | some c => if c.accept n then .ready ⟨mode,u,n⟩ else .reject .divides

inductive Inspected (f : Family) (x : Fields) : Decision → Prop
  | amount : Increment.Evaluates x.number none → Inspected f x (.reject .increment)
  | direction {n} : Increment.Evaluates x.number (some n) → x.direction = none →
      Inspected f x (.reject .mode)
  | missing {n m} : Increment.Evaluates x.number (some n) → x.direction = some m →
      x.smallest = none → Inspected f x (.reject .missing)
  | unit {n m tag} : Increment.Evaluates x.number (some n) → x.direction = some m →
      x.smallest = some tag → Options.unitName tag = none → Inspected f x (.reject .unit)
  | unsupported {n m u} : Increment.Evaluates x.number (some n) → x.direction = some m →
      x.unit = some u → limit f u = none → Inspected f x (.reject .family)
  | invalid {n m u c} : Increment.Evaluates x.number (some n) → x.direction = some m →
      x.unit = some u → limit f u = some c → (c.cap < n ∨ c.dividend % n ≠ 0) →
      Inspected f x (.reject .divides)
  | accepted {n m u c} : Increment.Evaluates x.number (some n) → x.direction = some m →
      x.unit = some u → limit f u = some c → (0 < n ∧ n ≤ c.cap ∧ n ∣ c.dividend) →
      Inspected f x (.ready ⟨m,u,n⟩)

theorem inspected (f : Family) (x : Fields) : Inspected f x (decideBag f x) := by
  unfold decideBag
  cases read : Increment.read x.number with
  | none => exact .amount (Increment.read_iff.mp read)
  | some n =>
    have amount := Increment.read_iff.mp read
    cases dir : x.direction with
    | none => exact .direction amount dir
    | some m =>
      cases unit : x.unit with
      | none =>
        cases tag : x.smallest with
        | none => exact .missing amount dir tag
        | some t =>
          rw [Fields.unit,tag] at unit
          exact .unit amount dir tag unit
      | some u =>
        dsimp only
        cases cap : limit f u with
        | none => exact .unsupported amount dir unit cap
        | some c =>
          dsimp only
          by_cases good : c.accept n = true
          · rw [ite_eq_left good]
            exact .accepted amount dir unit cap (admitted good)
          · rw [ite_eq_right good]
            have ne := Nat.ne_of_gt (Increment.within read).1
            exact .invalid amount dir unit cap ((exclusion (Bool.eq_false_iff.mpr good)).resolve_left ne)

end JsProof.Objects.Temporal.RoundGuard
