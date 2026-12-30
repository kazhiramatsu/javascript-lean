import Test262SmDelegateRead

/-!
Restricted source grammar for identity-preserving result streams and nested countdown generators. The argument n determines recursion in both shape and control.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDelegate
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open AsyncFromSync (booleanToken finish optionalComma)

def factory (ts : Tokens) : Option (Route × Tokens) := do
  let ts ← need [.word "function",.word "results",.lp,.word "results",.rp,.lc,
    .word "var",.word "i",.eq,.number 0,.semi] ts
  let method := need [.word "function",.word "iterator",.lp,.rp,.lc,.word "return",.word "this",.semi,.rc] ts
  let ts ← need [.word "function",.word "next",.lp,.rp,.lc,.word "return",.word "results",
    .lb,.word "i",.increment,.rb,.semi,.rc,.word "var"] (method.getD ts)
  let name := if method.isSome then "ret" else "iter"
  let ts ← finish (← need [.word name,.eq,.lc,.word "next",.colon,.word "next",.rc] ts)
  let ts ← if method.isSome then some ts else
    need [.word "var",.word "ret",.eq,.lc,.rc,.semi] ts
  let ts ← need [.word "ret",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq] ts
  let ts ← if method.isSome then take [.word "iterator",.semi] ts else do
    finish (← need [.word "function",.lp,.rp,.lc,.word "return",.word "iter",.semi,.rc] ts)
  let ts ← need [.word "return",.word "ret",.semi,.rc] ts
  pure (if method.isSome then .proxy else .separate,ts)

def parseChain (ts : Tokens) : Option Program := do
  let (route,ts) ← factory ts
  let ts ← need [.word "function",.star,.word "yield_results",.lp,.word "expected"] ts
  let recArg := take [.comma,.word "n"] ts
  let ts ← need [.rp,.lc,.word "return",.word "yield",.star] (recArg.getD ts)
  let ts ← match route with
    | .proxy => do
      guard recArg.isNone
      need [.word "new",.word "Proxy",.lp,.word "results",.lp,.word "expected",.rp,
        .comma,.lc,.rc,.rp] ts
    | .separate => do
      let ts ← if recArg.isSome then
        need [.word "n",.word "#cond",.word "yield_results",.lp,.word "expected",.comma,
          .word "n",.minus,.number 1,.rp,.colon] ts else some ts
      need [.word "results",.lp,.word "expected",.rp] ts
    | .direct => none
  let ts ← collect (route == .separate) (← take [.semi,.rc] ts)
  let (expected,ts) ← expectedList ts
  let ts ← need [.word "expected",.comma,.word "collect_results",.lp,.word "results",.lp,
    .word "expected",.rp,.rp,.rp,.semi] (← deep ts)
  let ts ← need [.word "expected",.comma,.word "collect_results",.lp,.word "yield_results",.lp,
    .word "expected"] (← deep ts)
  let (n,ts) ← if recArg.isSome then do numberToken (← take [.comma] ts) else some (0,ts)
  guard (n ≤ 128)
  let [] ← take [.rp,.rp,.rp,.semi] ts | none
  pure (.chain route n expected)

def parseLoop (ts : Tokens) : Option Program := do
  let ts ← need [.word "function",.star,.word "countdown",.lp,.word "n",.rp,.lc,
    .word "while",.lp,.word "n",.word "#gt",.number 0,.rp,.lc,.word "yield"] ts
  let before := take [.word "n",.semi] ts
  let ts ← if before.isSome then before else take [.lp] ts
  let ts ← need [.word "yield",.star,.word "countdown",.lp,.word "#dec",.word "n",.rp] ts
  let ts ← if before.isSome then some ts else take [.rp] ts
  let (answer,ts) ← numberToken (← need [.semi,.rc,.word "return"] ts)
  let ts ← collect false (← take [.semi,.rc] ts)
  let (expected,ts) ← expectedList ts
  let ts ← deep ts
  let first := take [.word "expected",.comma] ts
  let (n,ts) ← numberToken (← need [.word "collect_results",.lp,.word "countdown",.lp] (first.getD ts))
  guard (n ≤ 6)
  let ts ← take [.rp,.rp] ts
  let ts ← if first.isSome then some ts else take [.comma,.word "expected"] ts
  let [] ← endCheck ts | none
  pure (.loop (if before.isSome then .before else .returned) n answer first.isNone expected)

end JsProof.Test262.SmDelegate
