import Test262TemporalLunarUpdate
import ObjectTemporalCivilFault

/-!
The leap-month array retains both reference columns, including unused
ones. Destructuring differs between date, year-month and month-day
clients. The numeric overflow probes have independent inputs.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

structure Row where
  year : Int
  month : Nat
  code : Code
  day : Nat
  referenceYear : Int
  referenceDay : Option Nat
  deriving Lean.ToExpr, Repr

def Row.input (x : Row) (k : CalendarYear.Kind) (byCode : Bool) : Civil.Fields :=
  { year := some x.year
    month := if byCode then none else some x.month
    monthCode := if byCode then some x.code else none
    day := if k == .yearMonth then none else some x.day }

def Row.fields (x : Row) : Enumerate.Fields :=
  [(ascii "year",numeric x.year),(ascii "month",numeric x.month),
    (ascii "monthCode",.primitive (.text (ascii x.code.text))),(ascii "day",numeric x.day),
    (ascii "referenceYear",numeric x.referenceYear)] ++
    present "referenceDay" x.referenceDay (fun n => numeric n)

def Row.expected (x : Row) (k : CalendarYear.Kind) : View :=
  ⟨x.year,x.month,x.code.text,(x.input k false).day,midnight k,none⟩

structure Overflow where
  reject : Nat
  constrain : Nat
  expected : Code
  deriving Lean.ToExpr, Repr

def outside (k : CalendarYear.Kind) (x : Row) (n : Nat) : Civil.Fields :=
  {year := some x.year, month := some n, day := if k == .yearMonth then none else some 1}

structure Layout where
  params : Params
  excess : Overflow
  deriving Lean.ToExpr

structure Program where
  layout : Layout
  rows : List Row
  deriving Lean.ToExpr

def arguments (p : Params) (f : Civil.Fields) : Enumerate.Fields :=
  dateFields f ++ (if p.kind == .zoned then
    [(ascii "timeZone",.primitive (.text (ascii "UTC")))] else []) ++
    [(ascii "calendar",.primitive (.text (ascii p.system.name)))]

end JsProof.Test262.TemporalLunarPair
