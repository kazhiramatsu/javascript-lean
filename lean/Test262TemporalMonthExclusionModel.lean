import Test262TemporalMonthExclusionCounter

/-!
The unqualified month-day form excludes a code across all years.
Year-qualified requests additionally require an actual calendar
plan. Only a validly formed but impossible code warrants rejection.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthExclusion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalMonthBound (Mode excluded LiteralObject OptionsObject)
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric)
open GeneratorMeta (ascii key)
open Objects.Intl

structure Request where
  year : Option Nat
  code : Code
  mode : Mode
  deriving Lean.ToExpr

structure Program where
  family : Family
  first : List Request
  loopYear : Option Nat
  deriving Lean.ToExpr

def site (f : Family) : Site := ⟨f,.fromString⟩

def call (p : Program) (i : Nat) : Request := ⟨p.loopYear,leap i,.implicit⟩

def fields (f : Family) (inside : Bool) (x : Request) : Enumerate.Fields :=
  let calendar := (ascii "calendar",GeneratorMeta.str "hebrew")
  let day := (ascii "day",numeric 1)
  let code := (ascii "monthCode",GeneratorMeta.str x.code.text)
  if decide (f = Family.monthDay) && !inside then [calendar,code,day]
  else
    TemporalLunarDelta.present "year" x.year (fun y => numeric y) ++ [code] ++
    (if f = Family.yearMonth then [] else [day]) ++
    (if f = Family.dateTime ∨ f = Family.zonedDateTime then
        [(ascii "hour",numeric 12),(ascii "minute",numeric 34)] else []) ++
    (if f = Family.zonedDateTime then [(ascii "timeZone",GeneratorMeta.str "UTC")] else []) ++ [calendar]

def ready (f : Family) (x : Request) : Bool :=
  match x.year with
  | none => decide (f = Family.monthDay)
  | some y => decide (f = Family.yearMonth ∨ f = Family.date ∨ f = Family.dateTime ∨ f = Family.zonedDateTime) &&
      (Civil.System.hebrew.plan y).isSome

def test (f : Family) (inside : Bool) (x : Request) :=
  ready f x && excluded .hebrew x.code && TagOrder.ordinary (fields f inside x)

def checkFrom (p : Program) : Nat → Nat → Bool
  | 0,i => decide (i = 13)
  | k+1,i => (decide (i = 5) || test p.family true (call p i)) && checkFrom p k (i+1)

def check (p : Program) :=
  !p.first.isEmpty && p.first.all (test p.family false) && checkFrom p 12 1

end JsProof.Test262.TemporalMonthExclusion
