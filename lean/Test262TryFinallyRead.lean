import Test262TryFinallyCheck
import Test262AsyncFromSyncSyntax

/-!
Parse whole Scripts, including counter initialization, each fresh function expression, its unreachable or reachable fallback return, and explicit method arguments. Extra argument fn is a read of the current function, never an additional invocation. Both return and throw have no intervening line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFinally
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight textToken numberToken)

abbrev lex := AsyncFromSync.lexAll

def initial (ts : Tokens) : Option Tokens := do
  if let some ts := take [.word "var",.word "fn",.comma,.word "count",.eq,.lc,.rc,.semi] ts then
    take [.word "count",.dot,.word "catch",.eq,.number 0,.semi,
          .word "count",.dot,.word "finally",.eq,.number 0,.semi] ts
  else
    take [.word "var",.word "count",.eq,.lc,.word "catch",.colon,.number 0,.comma,
          .word "finally",.colon,.number 0,.rc,.semi,.word "var"] ts

def transfer (ts : Tokens) : Option (Step × Tokens) := do
  if let some ts := take [.word "return"] ts then
    let (msg,ts) ← textToken (← tight ts)
    pure (.give msg,← take [.semi,.rc] ts)
  else if let some ts := take [.word "throw"] ts then
    let ts ← tight ts
    if let some ts := take [.word "new",.word "Test262Error",.lp] ts then
      let (msg,ts) ← textToken ts
      pure (.fail msg,← take [.rp,.semi,.rc] ts)
    else
      let (msg,ts) ← textToken ts
      pure (.raise msg,← take [.semi,.rc] ts)
  else
    let (msg,ts) ← textToken ts
    pure (.normal msg,← take [.semi,.rc] ts)

def procedure (ts : Tokens) : Option (Body × Tokens) := do
  let ts ← take [.word "fn",.eq,.word "function",.lp,.rp,.lc,.word "try",.lc] ts
  let (first,ts) ← transfer ts
  let ts ← take [.word "catch",.lp,.word "e",.rp,.lc,
    .word "count",.dot,.word "catch",.addEq,.number 1,.semi] ts
  let (rescue,ts) ← transfer ts
  let ts ← take [.word "finally",.lc,
    .word "count",.dot,.word "finally",.addEq,.number 1,.semi] ts
  let (cleanup,ts) ← transfer ts
  let (fallback,ts) ← textToken (← tight (← take [.word "return"] ts))
  pure (⟨first,rescue,cleanup,fallback⟩,← take [.semi,.rc,.semi] ts)

def assertion (ts : Tokens) : Option (Claim × Tokens) := do
  let ts ← take [.word "assert",.dot] ts
  if let some ts := take [.word "throws",.lp,.word "Test262Error",.comma,.word "fn",.comma] ts then
    let (_,ts) ← textToken ts
    pure (.throws,← take [.rp,.semi] ts)
  else
    let ts ← take [.word "sameValue",.lp,.word "fn",.lp,.rp,.comma] ts
    let (want,ts) ← textToken ts
    let ts ← take [.comma] ts
    let extra := take [.word "fn",.comma] ts
    let (_,ts) ← textToken (extra.getD ts)
    pure (.same want extra.isSome,← take [.rp,.semi] ts)

def counter (key : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "count",
    .dot,.word key,.comma] ts
  let (n,ts) ← numberToken ts
  guard (decide (n ≤ 1))
  let (_,ts) ← textToken (← take [.comma] ts)
  pure (n,← take [.rp,.semi] ts)

def readRow (ts : Tokens) : Option (Row × Tokens) := do
  let (body,ts) ← procedure ts
  let (claim,ts) ← assertion ts
  let (c,ts) ← counter "catch" ts
  let (f,ts) ← counter "finally" ts
  pure (⟨body,claim,c,f⟩,ts)

def others : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ts ← take [.word "count",.dot,.word "catch",.eq,.number 0,.semi,
      .word "count",.dot,.word "finally",.eq,.number 0,.semi] ts
    let (row,ts) ← readRow ts
    pure (row :: (← others n ts))

def parse (ts : Tokens) : Option Program := do
  let (first,ts) ← readRow (← initial ts)
  pure ⟨first,← others 15 ts⟩

end JsProof.Test262.TryFinally
