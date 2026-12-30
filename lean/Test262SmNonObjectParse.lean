import Test262SmNonObjectRead

/-!
The direct consumers receive a fresh input from createIterable for each iteration. In the other program, the inline object method closes over the current loop binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmNonObject
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight optionalComma)
open SmDelegate (need)

def returnNext (ts : Tokens) : Option Program := do
  let (xs,ts) ← values 64 (← take [.word "var",.word "nonobjs",.eq,.lb] ts)
  let ts ← need [.word "function",.word "createIterable",.lp,.word "v",.rp,.lc,
    .word "var",.word "iterable",.eq,.lc,.rc,.semi,.word "iterable",.lb,.word "Symbol",.dot,
    .word "iterator",.rb,.eq,.word "function",.lp,.rp,.lc,
    .word "return",.lc,.word "next",.colon,.word "function",.lp,.rp,.lc,
    .word "return",.word "v",.semi,.rc,.rc,.semi,.rc,.semi,.word "return",.word "iterable",.semi,.rc] ts
  let ts ← take [.word "function",.word "f",.lp,.rp,.lc,.rc,.word "for",.lp,
    .word "var",.word "nonobj",.word "of",.word "nonobjs",.rp,.lc,
    .word "var",.word "iterable",.eq,.word "createIterable",.lp,.word "nonobj",.rp,.semi] ts
  pure (.returned xs (← consumers 64 ts))

def returnIterator (ts : Tokens) : Option Program := do
  let (xs,ts) ← values 64 (← take [.word "let",.word "primitives",.eq,.lb] ts)
  let ts ← need [.word "for",.lp,.word "let",.word "primitive",.word "of",.word "primitives",.rp,.lc,
    .word "let",.word "obj",.eq,.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,
    .word "return",.word "primitive",.semi,.rc,.rc,.semi] ts
  let [] ← need [.lc,.word "function",.star,.word "g",.lp,.rp,.lc,.word "yield",.star,.word "obj",.semi,.rc,
    .word "for",.lp,.word "let",.word "x",.word "of",.word "g",.lp,.rp,.rp,.lc,.rc,.rc,.rp,.semi,.rc]
    (← openCheck ts) | none
  pure (.iterable xs)

def parse (ts : Tokens) : Option Program := returnNext ts <|> returnIterator ts

end JsProof.Test262.SmNonObject
