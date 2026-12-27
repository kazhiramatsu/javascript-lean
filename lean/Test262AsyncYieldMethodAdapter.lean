import Test262AsyncYieldMethodRead

/-!
Exact source of the poisoned AsyncIteratorPrototype case. Both definitions have the mandated keys, messages and getter bodies. The client reports success with zero arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take)
open GeneratorMeta (ascii)

def getterBody (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "AsyncIteratorPrototype",
    .comma,.word "Symbol",.dot,.word name,.comma,.lc,.word "get",.lp,.rp,.lc] ts
  take [.word "new",.word "Error",.lp,.str (ascii ("@@" ++ name ++ " accessed")),
    .rp,.semi,.rc,.rc,.rp,.semi] (← AsyncFromSync.start "throw" ts)

def arrayClient (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "AsyncIteratorPrototype",.eq,.word "Object",.dot,
    .word "getPrototypeOf",.lp] ts
  let ts ← AsyncFromSync.start "async" ts
  let ts ← take [.word "function",.star,.lp,.rp,.lc,.rc,.dot,.word "constructor",
    .dot,.word "prototype",.dot,.word "prototype",.rp,.semi] ts
  let ts ← getterBody "asyncIterator" (← getterBody "iterator" ts)
  let ts ← AsyncFromSync.start "yield" (← generator "g" ts)
  let ts ← arrow (← take ([.star,.lb,.rb,.semi,.rc,.word "g",.lp,.rp,
    .dot,.word "next",.lp,.rp] ++ thenCall ++ [.lp,.rp]) ts)
  let [] ← take [.word "$DONE",.lp,.rp,.comma,.word "$DONE",.rp,.semi] ts | none
  return ⟨.emptyArray,[]⟩

end JsProof.Test262.AsyncYieldMethod
