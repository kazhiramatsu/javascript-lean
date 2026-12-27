import Test262AsyncInterleavedTokens

/-!
The producer, consumer, timer, checker and top-level calls are
distinct grammar productions. No shadowing, source remainder or
substitution of a test function is admitted. Return, yield and
postfix operations check the restricted line boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight start)
open GeneratorMeta (ascii)

def pushAwait : List Lexeme := [.word "function",.word "pushAwait",.lp]

def callAsync : List Lexeme := [.word "callAsync",.lp,.rp]

def showNumber (generator : Bool) (n : Nat) : List Lexeme :=
  if generator then [.number n] else [.str (ascii "Promise: " ++ [48+n])]

def chain (gen : Bool) (ts : Tokens) : Option Unit := do
  let ts ← take callAsync (← compare ts)
  let ts ← if gen then take [.dot,.word "next",.lp,.rp] ts else some ts
  let ts ← take [.semi,.word "new",.word "Promise",.lp,.word "function",.lp,
    .word "resolve",.rp,.lc] ts
  let ts ← append (showNumber gen 1) ts
  let ts ← take [.word "resolve",.lp,.rp,.semi,.rc,.rp,.dot,.word "then",.lp,
    .word "function",.lp,.rp,.lc] ts
  let ts ← append (showNumber gen 2) ts
  let [] ← take ([.rc,.rp,.dot,.word "then",.lp,.word "checkAssertions",.rp] ++ done) ts | none
  pure ()

def pair (ts : Tokens) : Option Flavor := do
  let ts ← take (pushAwait ++ [.word "value",.rp,.lc]) (← start "async" ts)
  let ts ← append [.str (ascii "Await: "),.plus,.word "value"] ts
  let ts ← start "async" (← take [.rc] ts)
  let ts ← take ([.word "function"] ++ callAsync ++ [.lc,
    .word "await",.word "pushAwait",.lp,.number 1,.rp,.semi,
    .word "await",.word "pushAwait",.lp,.number 2,.rp,.semi,.rc]) ts
  chain false ts
  pure .pair

def generator (ts : Tokens) : Option Flavor := do
  let ts ← take [.word "const",.word "iterations",.eq,.number 2,.semi] ts
  let ts ← take (pushAwait ++ [.rp,.lc]) (← start "async" ts)
  let ts ← append [.str (ascii "await")] ts
  let ts ← start "async" (← take [.rc] ts)
  let ts ← take ([.word "function",.star] ++ callAsync ++ [.lc,.word "for",.lp,.word "let",
    .word "i",.eq,.number 0,.semi,.word "i",.word "<",.word "iterations",.semi,.word "i"]) ts
  let ts ← take [.increment,.rp,.lc,.word "await",.word "pushAwait",.lp,.rp,.semi,.rc,
    .word "return"] (← tight ts)
  let ts ← take [.number 0,.semi,.rc] (← tight ts)
  chain true ts
  pure .generator

def producing (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.star,.word "naturalNumbers",.lp,.word "start",.rp,.lc,
    .word "let",.word "current",.eq,.word "start",.semi,.word "while",.lp,.word "current",
    .word ">",.number 0,.rp,.lc] (← start "async" ts)
  let ts ← take [.word "Promise",.dot,.word "resolve",.lp,.word "current"] (← start "yield" ts)
  take [.word "--",.rp,.semi,.rc,.rc] (← tight ts)

def consuming (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "trigger",.lp,.rp,.lc,.word "for",.word "await",
    .lp,.word "const",.word "num",.word "of",.word "naturalNumbers",.lp,.word "iterations",
    .rp,.rp,.lc] (← start "async" ts)
  let ts ← append [.str (ascii "Await: "),.plus,.word "num"] ts
  take [.rc,.rc] ts

def walk (ts : Tokens) : Option Flavor := do
  let ts ← take [.word "const",.word "iterations",.eq] ts
  let (n,ts) ← AsyncFromSync.numberToken ts
  guard (n ≤ 4)
  let ts ← consuming (← producing (← take [.semi] ts))
  let ts ← compare (← start "async" ts)
  let ts ← take [.word "function",.word "countdown",.lp,.word "counter",.rp,.lc] ts
  let ts ← append [.str (ascii "Promise: "),.plus,.word "counter"] ts
  let ts ← take [.word "if",.lp,.word "counter",.word ">",.number 0,.rp,.lc] ts
  let ts ← take ([.word "Promise",.dot,.word "resolve",.lp,.word "counter",.minus,.number 1,
    .rp,.dot,.word "then",.lp,.word "countdown",.rp,.semi,.rc,.word "else",.lc,
    .word "checkAssertions",.lp,.rp] ++ done) (← start "return" ts)
  let [] ← take [.rc,.rc,.word "trigger",.lp,.rp,.semi,.word "countdown",.lp,
    .word "iterations",.star,.number 2,.rp,.semi] ts | none
  pure (.walk n)

def parse (ts : Tokens) : Option Program := do
  let (expected,rest) ← declarations ts
  let flavor ← pair rest <|> generator rest <|> walk rest
  pure ⟨flavor,expected⟩

end JsProof.Test262.Interleaved
