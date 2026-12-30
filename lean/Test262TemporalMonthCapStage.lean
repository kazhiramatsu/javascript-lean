import ObjectTemporalMonthCapResolve
import Test262TemporalMonthReference

/-!
A block is one dense for-of loop or a single exceptional month.
Keep missing tuple fields distinct from an explicitly present year.
The helper's ISO table enumerates the twelve months of a leap year.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

/-- The argument written in the `year` field belongs to the calendar;
the expected year in each check belongs to the ISO reference date. -/
inductive Kind where
  | western (year : Nat)
  | group (days : Nat)
  | regular
  | extra
  | pairs (fallback : Bool)
  | lunar
  | leap (named : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

structure Entry where
  code : Code
  reference : Option Nat := none
  deriving DecidableEq, Repr, Lean.ToExpr

structure Block where
  kind : Kind
  list : List Entry
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  system : Civil.System
  blocks : List Block
  deriving Lean.ToExpr

def firstYear (a : Entry) := a.reference.getD 1972

def westernDays (m : Nat) :=
  (CalendarMonth.width (CalendarYear.Pattern.western.widths true) (m-1)).getD 0

def isoEntries : List Entry := (List.range 12).map fun i => ⟨⟨i+1,false⟩,none⟩

def Kind.days (k : Kind) (a : Entry) : Nat :=
  match k with
  | .western _ => westernDays a.code.number
  | .group d => d
  | .extra => 6
  | _ => 30

def Kind.mode : Kind → Mode
  | .lunar | .leap false => .implicit
  | _ => .constrain

def Kind.equality : Kind → Bool
  | .leap _ => true
  | _ => false

def Kind.admits (k : Kind) (a : Entry) : Bool :=
  match k with
  | .western _ => !a.code.leap && decide (1 ≤ a.code.number ∧ a.code.number ≤ 12) && a.reference.isNone
  | .extra => decide (a = ⟨⟨13,false⟩,some 1971⟩)
  | .lunar | .pairs false | .leap _ => a.reference.isSome
  | .pairs true => true
  | _ => a.reference.isNone

end JsProof.Test262.TemporalMonthCap
