import Test262TemporalDay
import Test262TemporalMonthRead
import ObjectCountedLoopRun

/-!
A finite loop creates calendar dates at day one. Both calls add
one to the number of days that was read from this particular date.
The first omits its options. The second passes the rejection option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalEnd
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key str)
open TemporalMerge (Params Calendars Live At Ready OptionAt Prepared property prepare
  Observed observed allocated origin put)
open TopLevel (Env Cell Goal)
open TemporalDay (Trial Extension Step)
open CountedLoop (value)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalYear.lexAll

structure Program where
  params : Params
  year : Nat
  limit : Nat
  deriving Lean.ToExpr

open TemporalLex (take arrow)

def call (ts : Tokens) := take [.word "date",.dot,.word "with",.lp,.lc,
  .word "day",.colon,.word "daysInMonth",.plus,.number 1,.rc] ts

def parse (ts : Tokens) : Option Program := do
  let (calendar,t) ← TemporalDay.Parser.setup ts
  let (y,t) ← TemporalMerge.Parser.unsigned (← take [.word "const",.word "year",.eq] t)
  let (some n,t) ← TemporalMonth.Parser.inner false (← take [.semi] t) | none
  let (k,t) ← TemporalMonth.Parser.construct t
  guard (k ≠ .yearMonth)
  let t ← take [.word "const",.word "daysInMonth",.eq,.word "date",.dot,.word "daysInMonth",.semi] t
  let t ← call (← take [.word "const",.word "oneDayPastMonthEnd",.eq] t)
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "oneDayPastMonthEnd",.dot,.word "day",.comma,.word "daysInMonth",.rp,.semi] t
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t)
  let [] ← take [.comma,.word "options",.rp,.rp,.semi,.rc] (← call t) | none
  return ⟨⟨calendar,k⟩,y,n⟩

def input (p : Program) (m : Nat) : Fields :=
  { year := some p.year, month := some m, day := some 1 }

def first (p : Program) (m : Nat) :=
  createDate p.params.system p.params.kind (input p m)

def length (v : DateValue) : Option Nat :=
  CalendarMonth.width v.calendarYear.widths (v.place.month - 1)

def plain (p : Program) (v : DateValue) (n : Nat) : Trial :=
  let view := { v.read p.params.system p.params.kind with day := some n }
  ⟨.day (n+1),false,some ⟨view,false⟩⟩

def rejected (n : Nat) : Trial := ⟨.day (n+1),true,none⟩

def test (p : Program) (m : Nat) : Bool :=
  match first p m with
  | none => false
  | some v =>
    match length v with
    | none => false
    | some n =>
      decide (0 < n ∧ n ≤ 31) && ((plain p v n).check p.params v && (rejected n).check p.params v)

def check (p : Program) :=
  decide (p.params.kind ≠ .yearMonth ∧ 1 < p.limit ∧ p.limit ≤ 14) &&
    CountedLoop.checks (test p) 1 (p.limit-1)

end JsProof.Test262.TemporalEnd
