import Test262OptionalLoopRun
import Test262OptionalLex

/-!
Require all four throw assertions in their original order.
The head expression must be either an empty object literal or the
binding initialized to undefined, and the body must be empty. A line
break before a postfix increment is always rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalLoop
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)
open AsyncFromSync (numberToken textToken)
open Optional (link)

def access (id : String) := [Lexeme.word id,link,.word "a"]

def bump (id : String) (ts : Tokens) : Option Tokens := do
  take [.increment] (← tight (← take [.word id] ts))

def countBody (ts : Tokens) : Option Tokens := do
  let ts ← bump "count" (← take [.lc] ts)
  take [.semi,.word "break",.semi,.rc] ts

def objectA := take [.word "const",.word "obj",.eq,.lc,.word "a",.colon,.word "true",.rc,.semi]

def whileBody (skip : Bool) (ts : Tokens) : Option Tokens := do
  let guardTokens := [Lexeme.word "while",.lp] ++ access "obj" ++ [.rp]
  if skip then
    let ts ← countBody (← take [.word "do"] ts)
    take (guardTokens ++ [.semi]) ts
  else countBody (← take guardTokens ts)

def sameValue := take [.word "assert",.dot,.word "sameValue",.lp]

def single (ts : Tokens) : Option Program := do
  let ts ← take [.word "let",.word "count",.eq,.number 0,.semi] ts
  let ts ← objectA ts
  let skip := (take [.word "do"] ts).isSome
  let ts ← whileBody skip ts
  let (n,ts) ← numberToken (← sameValue ts)
  let [] ← take [.comma,.word "count",.rp,.semi] ts | none
  pure (.single skip n)

def propertyNames (ts : Tokens) : Option Program := do
  let ts ← take [.word "const",.word "obj",.eq,.lc,.word "inner",.colon,.lc,
    .word "a",.colon,.number 1,.comma,.word "b",.colon,.number 2,.rc,.rc,.semi,
    .word "let",.word "str",.eq,.str [],.semi,.word "for",.lp,.word "const",.word "key",
    .word "in",.word "obj",link,.word "inner",.rp,.lc,.word "str",.addEq,.word "key",
    .semi,.rc] ts
  let (s,ts) ← textToken (← sameValue ts)
  let [] ← take [.comma,.word "str",.rp,.semi] ts | none
  pure (.keyList s)

def failure (literal block : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "for",.lp,.word "const",.word "key",.word "of"] ts
  let ts ← take (if literal then [.lc,.rc] else [.word "obj"]) ts
  let ts ← take [link,.word "a",.rp] ts
  let ts ← take (if block then [.lc,.rc] else [.semi]) ts
  take [.rc,.rp,.semi] ts

def failures (ts : Tokens) : Option Program := do
  let ts ← failure true true (← failure true false ts)
  let ts ← take [.word "const",.word "obj",.eq,.word "undefined",.semi] ts
  let [] ← failure false false (← failure false true ts) | none
  pure .fails

end JsProof.Test262.OptionalLoop
