import Test262FunctionQueuedSearchTrace

/-! Only the two complete expression statements immediately before the closing braces may omit semicolons. Bind the top-level actual value independently of the optional explicit expected value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

abbrev lexAll := FunctionAlias.lex

def beforeBrace (ts : Tokens) : Option Tokens :=
  if let some t := take [.semi,.rc] ts then some t else take [.rc] ts

def status (ts : Tokens) : Option (Text × Text × Tokens) := do
  let ⟨.str actual,_⟩::t ← take [.word "var",.word "actual",.eq] (← startOf ts) | none
  let t ← take [.semi,.word "var",.word "expect",.eq] t
  if let ⟨.str s,_⟩::t := t then return (actual,s,← take [.semi] t)
  return (actual,actual,← take [.word "actual",.semi] t)

def setupTimer (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "Timer",.lp,.rp,.lc,.rc,
    .word "Timer",.dot,.word "prototype",.eq,.lc,.word "initWithCallback",.colon,
    .word "function",.lp,.word "o",.rp,.lc] ts
  let t ← beforeBrace (← take [.word "Timer",.dot,.word "q",.dot,.word "push",
    .lp,.word "o",.rp] t)
  take [.rc,.semi,.word "Timer",.dot,.word "q",.eq,.lb,.rb,.semi] t

def setupSearch (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "later",.semi,.word "var",.word "ac",.eq,.lc,
    .word "startSearch",.colon,.word "function",.lp,.word "q",.comma,.word "s",
    .comma,.word "n",.comma,.word "o",.rp,.lc,.word "later",.eq,.word "o"] ts
  let t ← beforeBrace t
  take [.rc,.semi,.word "var",.word "bm",.eq,.lc,.word "insertBookmark",.colon,
    .word "function",.lp,.rp,.lc,.rc,.comma,.word "getIdForItemAt",.colon,
    .word "function",.lp,.rp,.lc,.rc,.rc,.semi] t

end JsProof.Test262.FunctionQueuedSearch
