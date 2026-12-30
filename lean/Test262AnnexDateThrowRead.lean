import Test262AnnexDateThrowRun
import Test262DateFailureRead

/-! One captured throwing valueOf and one fresh Symbol. No statements
between attempts can change the local bindings or the Date prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateThrow
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateRealm (Holds Created)
open DateFailure (Available Harness)
open DateHook (Hook Clean)
open TemporalLex (Tokens Reader take word string endTest)
open DateExpr.Parser (signed)

abbrev lexAll := TemporalLex.lexAll

def attempt (argument : String) : Reader String := fun ts => do
  let (name,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  guard (name == "Test262Error" || name == "TypeError")
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "date",.dot,
    .word "setYear",.lp,.word argument,.rp,.semi,.rc] t
  return (name,← endTest t)

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← signed (← take [.word "var",.word "date",.eq,.word "new",.word "Date",.lp] ts)
  let (desc,t) ← string (← take [.rp,.semi,.word "var",.word "symbol",.eq,
    .word "Symbol",.lp] t)
  let t ← DateFailure.Parser.object "year" (← take [.rp,.semi] t)
  let ⟨.js (.word "new"),false⟩::t ← take [.word "throw"] t | none
  let (first,t) ← attempt "year" (← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] t)
  let (second,[]) ← attempt "symbol" t | none
  return ⟨n,desc,first == "Test262Error",second == "TypeError"⟩

end JsProof.Test262.AnnexDateThrow
