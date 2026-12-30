import Test262TemporalMonthExclusionStart

/-!
The initial calls and the loop must invoke the same family.
Require the same index in the condition, increment, continue and
two-digit interpolation. No line break is permitted before ++.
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
open TemporalLex (take arrow family string)
open TemporalMerge.Parser (unsigned)

def introductory (ts : Tokens) : Option ((Family × List Request) × Tokens) := do
  if let some ((f,a),t) := literal ts then
    let ((g,b),t) ← literal t
    guard (f = g)
    return ((f,[a,b]),t)
  let (a,t) ← TemporalMonthBound.request .implicit ts
  let (b,t) ← TemporalMonthBound.request .constrain t
  let (c,t) ← TemporalMonthBound.request .reject t
  return ((.monthDay,[⟨none,a,.implicit⟩,⟨none,b,.constrain⟩,⟨none,c,.reject⟩]),t)

def head (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 1,.semi,.word "i",
    .word "#le",.number 12,.semi,.word "i"] ts
  let ⟨.js .increment,false⟩::t := t | none
  take [.rp,.lc,.word "if",.lp,.word "i",.same,.number 5,.rp,.word "continue",.semi,
    .word "const",.word "monthCode",.eq,
    .word (TemporalInfinity.mark "M${ i.toString().padStart(2, \"0\") }L"),.semi] t

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "calendar",.eq,.str (ascii "hebrew"),.semi] ts
  let ((f,first),t) ← introductory t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc,.word "Temporal",.dot,.word f.name,.dot,.word "from",
    .lp,.lc] (← head t)
  let (year,t) ← if f = .monthDay then some (none,t) else do
    let (y,t) ← unsigned (← take [.word "year",.colon] t)
    pure (some y,← take [.comma] t)
  let t ← tail f (← take [.word "monthCode",.comma] t)
  let [] ← take [.rp,.semi,.rc] t | none
  return ⟨f,first,year⟩

end JsProof.Test262.TemporalMonthExclusion
