import Test262SmBreakRun

/-!
Explicit declarations and both loops. A successful parse must consume both assertions and both return handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmBreak
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight optionalComma)
open SmDelegate (need)

open AsyncFromSync (numberToken)
abbrev lex := SmDelegate.lex

def generator (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← need [.word "function",.star,.word name,.lp,.rp,.lc,.word "let",.word "iter",.eq,.lc,
    .lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,.word "return",.word "this",.semi,
    .rc,.comma,.word "next",.lp,.rp,.lc,.word "return",.lc,.word "value",.colon] ts
  let (v,ts) ← numberToken ts
  let ts ← take [.comma,.word "done",.colon,.word "false",.rc,.semi,.rc,.comma,.word "return",
    .lp,.rp,.lc] ts
  pure (v,ts)

def loop (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← need [.rc,.rc,.semi,.word "for",.lp,.word "const",.word "i",.word "of",.word "iter",
    .rp,.lc,.word "yield",.word "i",.semi,.rc,.rc] ts
  let ts ← if name = "wrapThrow" then do
      let ts ← take [.word "assertThrowsValue",.lp,.lp,.rp] ts
      take [.arrow,.lc] (← tight ts)
    else some ts
  take [.word "for",.lp,.word "const",.word "i",.word "of",.word name,.lp,.rp,.rp,
    .lc,.word "break",.semi,.rc] ts

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "returnCalled",.eq,.number 0,.semi] ts
  let (a,ts) ← generator "wrapNoThrow" ts
  let ts ← tight (← take [.word "returnCalled"] ts)
  let ts ← loop "wrapNoThrow" (← need [.increment,.semi,.word "return",.lc,.rc,.semi] ts)
  let (count,ts) ← numberToken (← take [.word "returnCalled",.comma] (← SmDelegate.eqCheck ts))
  let (b,ts) ← generator "wrapThrow" (← SmDelegate.endCheck ts)
  let (err,ts) ← numberToken (← need [.word "throw"] ts)
  let ts ← loop "wrapThrow" (← take [.semi] ts)
  let (want,ts) ← numberToken (← take [.rc,.comma] ts)
  let [] ← SmDelegate.endCheck ts | none
  pure ⟨a,count,b,err,want⟩

end JsProof.Test262.SmBreak
