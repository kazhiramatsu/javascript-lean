import Test262ForInReturnProgram

/-!
Read all function and loop statements and both assertions. No
additional expressions or line terminators after throw, return or
the operand of postfix increment are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInReturn
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open ForOf (smallNumber increment initializeVar assertion semi)

/-- A terminal sentinel immediately precedes a right brace, possibly
with ASI at that brace. Consume the brace to enforce that restriction. -/
def endBlock (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "$DONOTEVALUATE",.lp,.rp] ts
  take [.semi,.rc] ts <|> take [.rc] ts

def returnedBlock (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "return"] (← increment "i" ts)
  let (n,ts) ← smallNumber (← tight ts)
  pure (n,← endBlock (← semi ts))

def caught := take [.word "catch",.lp,.word "err",.rp,.lc]

def recover (ts : Tokens) : Option (Place × Nat × Tokens) := do
  let ts ← take [.word "try",.lc,.word "throw"] ts
  let ts ← take [.word "new",.word "Error",.lp,.rp,.semi,.rc] (← tight ts)
  let (n,ts) ← returnedBlock (← caught ts)
  pure (.recover,n,← endBlock ts)

def attempt (ts : Tokens) : Option (Place × Nat × Tokens) := do
  let (n,ts) ← returnedBlock (← take [.word "try",.lc] ts)
  pure (.attempt,n,← endBlock (← endBlock (← caught ts)))

def cleanup (ts : Tokens) : Option (Place × Nat × Tokens) := do
  let ts ← take [.word "try",.lc,.rc,.word "finally",.lc] ts
  let (n,ts) ← returnedBlock ts
  pure (.cleanup,n,← endBlock ts)

def direct (ts : Tokens) : Option (Place × Nat × Tokens) := do
  let (n,ts) ← returnedBlock ts
  pure (.direct,n,ts)

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "obj",.eq,.lc,.word "name",.colon] ts
  let (data,ts) ← Completions.literal ts
  let ts ← initializeVar "i" (.number 0) (← take [.rc,.semi] ts)
  let ts ← take [.word "var",.word "result",.eq,.lp,.word "function",.lp,.rp,.lc,
    .word "for",.lp,.word "var",.word "x",.word "in",.word "obj",.rp,.lc] ts
  let (place,n,ts) ← direct ts <|> recover ts <|> attempt ts <|> cleanup ts
  let ts ← take [.rp,.lp,.rp,.semi] (← endBlock ts)
  let (expected,ts) ← assertion "result" ts
  let (visits,[]) ← assertion "i" ts | none
  pure ⟨data,place,n,expected,visits⟩

end JsProof.Test262.ForInReturn
