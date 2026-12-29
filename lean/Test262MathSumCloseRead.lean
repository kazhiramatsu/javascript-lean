import Test262MathSumCloseLex

/-!
A complete Test262 client containing two immediate type failures, two poisoning methods, four observed arrays and a custom iterator. Each call, return, assertion and binding is mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumClose
open JsProof.Values JsProof.Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open IteratorResult (doneKey valueKey)
open MathSum (State Fold box)

open JsProof.Test262.Runtime (Lexeme)

def init (name : String) : List Lexeme := [.word "var",.word name,.eq,.number 0,.semi]

def method (id counter : String) : List Lexeme := [.word id,.colon,.word "function",.lp,.rp,.lc,
  .increment,.word counter,.semi,.word "return"]

def custom (ts : Tokens) : Option Tokens := do
  let .token .lc false::t ← take (init "nextCalls" ++ init "returnCalls" ++
    [.word "var",.word "iterator",.eq,.lc] ++ method "next" "nextCalls") ts | none
  let .token .lc false::t ← take ([.word "done",.colon,.word "false",.comma,.word "value",.colon,
    .word "objectWithValueOf",.rc,.semi,.rc,.comma] ++ method "return" "returnCalls") t | none
  let .token (.word "iterator") false::t ← take [.rc,.semi,.rc,.rc,.semi,.word "var",.word "iterable",
    .eq,.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.colon,.word "function",.lp,.rp,.lc,
    .word "return"] t | none
  take ([.semi,.rc,.rc,.semi] ++ opening ++ [.word "iterable"] ++ closing) t

def parse (ts : Tokens) : Option Program := do
  let .bigintZero::t ← take (opening ++ [.lb,.lc,.rc,.rb] ++ closing ++ opening ++ [.lb]) ts | none
  let t ← take ([.rb] ++ closing ++ init "coercions" ++ [.word "var",.word "objectWithValueOf",.eq,.lc]) t
  let (v,t) ← trap "valueOf" t
  let (s,t) ← trap "toString" (← take [.comma] t)
  let (p,t) ← probe (← take [.rc,.semi] t)
  let (q,t) ← probe t
  let (r,t) ← probe t
  let (w,t) ← probe t
  let (c,t) ← count "coercions" (← custom t)
  let (n,t) ← count "nextCalls" t
  let (m,[]) ← count "returnCalls" t | none
  return ⟨v,s,[p,q,r,w],c,n,m⟩

end JsProof.Test262.MathSumClose
