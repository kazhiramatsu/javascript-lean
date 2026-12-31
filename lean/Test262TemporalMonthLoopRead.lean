import ObjectTemporalMonthLoopCode
import Test262TemporalLunarDeltaRealm
import Test262TemporalYearRead
import ObjectCountedLoopRun

/-!
Parse both var loops, including the no-line-terminator restriction on each postfix increment. The bounds keep execution finite and every month is checked before accessing its code.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthLoop
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Host Start)
open TemporalDay (Extension)
open TemporalMove (Context State make)
open TemporalLex (take)
open GeneratorMeta (V key)
open TopLevel (Env)
open CountedLoop (checks Increment value)
open TemporalChain (Global Write)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalYear.lexAll

structure Program where
  start : Nat
  stop : Nat
  kind : CalendarYear.Kind
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (first,last,t) ← TemporalYear.Parser.loop ts
  let t ← take [.word "for",.lp,.word "var",.word "month",.eq,.number 1,.semi,
    .word "month",.word "#less",.number 13,.semi,.word "month"] t
  let ⟨.js .increment,false⟩::t := t | none
  let (family,t) ← TemporalLex.family (← take [.rp,.lc,.word "const",.word "date",.eq] t)
  let k ← CalendarYear.ofFamily family
  let t ← take [.dot,.word "from",.lp,.lc,.word "year",.comma,.word "month"] t
  let t ← TemporalYear.Parser.tail k t
  let t := (take [.comma] t).getD t
  let [] ← take [.rc,.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "date",.dot,.word "monthCode",.dot,.word "endsWith",.lp,.str (Options.ascii "L"),
    .rp,.comma,.word "false",.rp,.semi,.rc,.rc] t | none
  return ⟨first,last,k⟩

def Program.params (p : Program) : Params := ⟨.iso,p.kind⟩

def Program.context (p : Program) : Context := ⟨p.params,false⟩

def input (p : Program) (y m : Nat) : Start :=
  ⟨{year := some y, month := some m, day := if p.kind = .yearMonth then none else some 1},false⟩

def one (p : Program) (y m : Nat) := (make p.context {} (input p y m)).isSome
def twelve (p : Program) (y : Nat) := checks (one p y) 1 12

def check (p : Program) :=
  decide (p.start < p.stop ∧ p.stop ≤ 10000 ∧ p.stop - p.start ≤ 10) &&
    checks (twelve p) p.start (p.stop-p.start)

end JsProof.Test262.TemporalMonthLoop
