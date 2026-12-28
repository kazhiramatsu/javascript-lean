import Test262AsyncOptionalAwaitExact
import Test262OptionalLex

/-!
The source determines the upper bound and the assertion's first
argument. Check no line terminator after return, after async, or
before the postfix increment. Reject all trailing statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalAwait
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)
open AsyncFromSync (start)

def integer : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_⟩ :: ts => some (n,ts)
  | _ => none

def iterable (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "const",.word "obj",.eq,.lc,.word "iterable",.colon,.lc,
    .lb,.word "Symbol",.dot,.word "asyncIterator",.rb,.lp,.rp,.lc] ts
  let ts ← start "return" ts
  let ts ← take [.lc,.word "i",.colon,.number 0,.comma,.word "next",.lp,.rp,.lc,
    .word "if",.lp,.word "this",.dot,.word "i",.word "<"] ts
  let (limit,ts) ← integer ts
  let ts ← start "return" (← take [.rp,.lc] ts)
  let ts ← take [.word "Promise",.dot,.word "resolve",.lp,.lc,.word "value",.colon,
    .word "this",.dot,.word "i"] ts
  let ts ← take [.increment,.comma,.word "done",.colon,.word "false",.rc,.rp,.semi,.rc]
    (← tight ts)
  let ts ← start "return" ts
  let ts ← take [.word "Promise",.dot,.word "resolve",.lp,.lc,.word "done",.colon,
    .word "true",.rc,.rp,.semi,.rc,.rc,.semi,.rc,.rc,.rc,.semi] ts
  pure (limit,ts)

def callback (ts : Tokens) : Option Nat := do
  let ts ← start "async" ts
  let ts ← take [.word "function",.word "checkAssertions",.lp,.rp,.lc,.word "let",
    .word "count",.eq,.number 0,.semi,.word "for",.word "await",.lp,.word "const",
    .word "num",.word "of",.word "obj",Optional.link,.word "iterable",.rp,.lc,
    .word "count",.addEq,.word "num",.semi,.rc,.word "assert",.dot,.word "sameValue",.lp] ts
  let (expected,ts) ← integer ts
  let [] ← take [.comma,.word "count",.rp,.semi,.rc,.word "asyncTest",.lp,
    .word "checkAssertions",.rp,.semi] ts | none
  pure expected

def syntaxTree (ts : Tokens) : Option Program := do
  let (limit,ts) ← iterable ts
  let expected ← callback ts
  guard (limit ≤ 16)
  pure ⟨limit,expected⟩

def parse (ts : Tokens) : Option Program := do
  let p ← syntaxTree ts
  guard (Safe p)
  pure p

theorem safe {ts : Tokens} {p : Program} (parsed : parse ts = some p) : Safe p := by
  unfold parse at parsed
  obtain ⟨q,_,ok⟩ := AsyncEdge.bind_some parsed
  obtain ⟨_,yes,ok⟩ := AsyncEdge.bind_some ok
  cases ok
  exact AsyncEdge.guard_true yes

end JsProof.Test262.OptionalAwait
