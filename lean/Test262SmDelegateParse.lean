import Test262SmDelegateChain

/-!
Exact receiver, accessors and counter update positions. The two assertions on log straddle the request to the exhausted generator.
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

def setNext := need [.word "this",.dot,.word "next",.eq,.word "next",.semi,
  .word "this",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq]

def parseArgs (ts : Tokens) : Option Program := do
  let ts ← need [.word "function",.word "Iter",.lp,.rp,.lc,.word "function",.word "next",.lp,.rp,.lc,
    .word "if",.lp,.word "arguments",.dot,.word "length",.word "#ne"] ts
  let (argc,ts) ← numberToken ts
  let (v,ts) ← numberToken (← need [.rp,.word "throw",.word "Error",.semi,
    .word "return",.lc,.word "value",.colon] ts)
  let ts ← setNext (← take [.comma,.word "done",.colon,.word "true",.rc,.rc] ts)
  let ts ← need [.word "function",.lp,.rp,.lc,.word "return",.word "this",.semi,.rc] ts
  let ts ← delegate (← take [.rc] (← finish ts))
  let ts ← need [.word "var",.word "iter",.eq,.word "delegate",.lp,.word "new",.word "Iter",
    .lp,.rp,.rp,.semi] ts
  let (expected,ts) ← record (← take [.word "iter",.dot,.word "next",.lp,.rp,.comma] (← deep ts))
  let [] ← endCheck ts | none
  pure (.args argc v expected)

def logCheck (ts : Tokens) : Option (Text × Tokens) := do
  let (xs,ts) ← textToken (← take [.word "log",.comma] (← eqCheck ts))
  pure (xs,← endCheck ts)

def pulls : Nat → Read Nat
  | 0,_ => none
  | n+1,ts => do
    if let some rest := take [.word "outer",.dot,.word "next",.lp,.rp,.semi] ts then
      let (count,t) ← pulls n rest
      pure (count+1,t)
    else pure (0,ts)

def parseGetter (ts : Tokens) : Option Program := do
  let ts ← collect false (← take [.word "var",.word "log",.eq,.str [],.semi] ts)
  let ts ← need [.word "function",.word "Iter",.lp,.word "val",.comma,.word "count",.rp,.lc,
    .word "function",.word "next",.lp,.rp,.lc,.word "log",.addEq,.str [110],.semi,
    .word "return",.lc,.word "get",.word "done",.lp,.rp,.lc,.word "log",.addEq,.str [100],.semi,
    .word "return",.word "count",.word "#dec",.word "#eq",.number 0,.semi,.rc,.comma] ts
  let ts ← need [.word "get",.word "value",.lp,.rp,.lc,.word "log",.addEq,.str [118],.semi,
    .word "return",.word "val",.semi,.rc,.rc,.rc,.word "function",.word "iterator",.lp,.rp,.lc,
    .word "log",.addEq,.str [105],.semi,.word "return",.word "this",.semi,.rc] ts
  let ts ← delegate (← take [.word "iterator",.semi,.rc] (← setNext ts))
  let (v,ts) ← numberToken (← take [.word "var",.word "inner",.eq,.word "new",.word "Iter",.lp] ts)
  let (n,ts) ← numberToken (← take [.comma] ts)
  guard (n ≤ 64)
  let ts ← take [.rp,.semi,.word "var",.word "outer",.eq,.word "delegate",.lp,.word "inner",.rp,.semi] ts
  let (k,ts) ← pulls 66 ts
  let (first,ts) ← logCheck ts
  let (closed,ts) ← record (← take [.word "outer",.dot,.word "next",.lp,.rp,.comma] (← deep ts))
  let (last,[]) ← logCheck (← endCheck ts) | none
  pure (.getter v n k first closed last)

def parse (ts : Tokens) : Option Program :=
  parseChain ts <|> parseLoop ts <|> parseArgs ts <|> parseGetter ts

end JsProof.Test262.SmDelegate
