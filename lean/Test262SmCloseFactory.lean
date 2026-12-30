import Test262SmCloseRun
import Test262FunctionAliasChunk

/-!
Only the specified counter increments, optional throw method, return payloads and parameter check are executable. The computed iterator field always belongs to the captured iterable binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClose
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight booleanToken textToken numberToken)
open SmDelegate (need eqCheck endCheck)
open YieldDelegate (Method)

abbrev lex := FunctionAlias.lex

def count : Method → String
  | .next => "nextCalled"
  | .leave => "returnCalled"
  | .raise => "throwCalled"

def initCounter (kind : Method) := take [.word "var",.word (count kind),.eq,.number 0,.semi,
  .word "var",.word (count kind ++ "Expected"),.eq,.number 0,.semi]

def update (kind : Method) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word (count kind)] ts)
  take [.increment,.semi] ts

def head (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "test",.lp,.rp,.lc] ts
  let ts ← initCounter .raise (← initCounter .next (← initCounter .leave ts))
  take [.word "var",.word "iterable",.eq,.lc,.rc,.semi] ts

def readRelease (ts : Tokens) : Option (Release × Tokens) := do
  let ts ← take [.word "return",.lp] ts
  if let some t := take [.word "x",.rp,.lc] ts then
    let (want,t) ← textToken (← take [.word "x",.comma] (← eqCheck t))
    let t ← update .leave (← endCheck t)
    let t ← need [.word "return",.lc,.word "done",.colon,.word "true",.rc,.semi,.rc] t
    pure (.checked want,t)
  else
    let t ← update .leave (← take [.rp,.lc] ts)
    if let some after := need [.word "throw"] t then
      let (msg,after) ← textToken after
      pure (.raised msg,← take [.semi,.rc] after)
    else
      let t ← need [.word "return"] t
      if let some (n,t) := numberToken t then
        pure (.primitive n,← take [.semi,.rc] t)
      else
        let (b,t) ← booleanToken (← take [.lc,.word "done",.colon] t)
        let (v,t) ← if let some after := take [.comma,.word "value",.colon] t then do
            let (v,t) ← textToken after
            pure (some v,t)
          else pure (none,t)
        pure (.fields b v,← take [.rc,.semi,.rc] t)

def factory (ts : Tokens) : Option (Factory × Tokens) := do
  let ts ← need [.word "iterable",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,.word "function",
    .lp,.rp,.lc,.word "return",.lc,.word "next",.lp,.rp,.lc] ts
  let prefixCall := update .next ts
  let ts ← need [.word "return",.lc,.word "done",.colon,.word "false",.rc,.semi,.rc,.comma] (prefixCall.getD ts)
  let onThrow := do
    let tail ← take [.word "throw",.lp,.word "e",.rp,.lc] ts
    need [.word "throw",.word "e",.semi,.rc,.comma] (← update .raise tail)
  let (release,ts) ← readRelease (onThrow.getD ts)
  let ts ← take [.rc,.semi,.rc,.semi] ts
  pure (⟨prefixCall.isSome,onThrow.isSome,release⟩,ts)

def generator := need [.word "function",.star,.word "y",.lp,.rp,.lc,.word "yield",.star,
  .word "iterable",.semi,.rc]

end JsProof.Test262.SmClose
