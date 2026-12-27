import Test262ForOfResultSyntax

/-!
Repeated first-result tests create a new next closure per loop.
An explicit reset is mandatory before every observed iteration count.
The alternate syntax uses a Proxy to forward the initial next lookup
to the original iterator's own data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
open AsyncFromSync (take)
open JsProof.Test262.Runtime (Lexeme)

def declaration (name : String) (ts : Tokens) : Option Tokens :=
  take [.word "var",.word name,.eq,.lc,.rc,.semi] ts

def iteratorMethod := take ([.word "iterable",.lb,.word "Symbol",.dot,.word "iterator",
  .rb,.eq] ++ phrase)

def expectError := take ([.word "assert",.dot,.word "throws",.lp,.word "TypeError",
  .comma] ++ phrase)

def resultLiteral := take [.lc,.word "value",.colon,.word "null",.comma,
  .word "done",.colon,.word "true",.rc,.semi]

def shifting (localName next last : String) (ts : Tokens) : Option Tokens := do
  let ts ← take ([.lc,.word "next",.colon] ++ phrase) ts
  let ts ← take [.word "var",.word localName,.eq,.word next,.semi,
    .word next,.eq,.word last,.semi] ts
  take [.word localName,.semi,.rc,.rc,.semi] (← ret ts)

def repeatedSetup (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← take [.word "var"] ts
  let counter := take [.word "i",.comma] ts
  let ts ← take [.word "firstIterResult",.semi] (counter.getD ts)
  let ts ← iteratorMethod ts
  let ts ← resultLiteral (← take [.word "var",.word "finalIterResult",.eq] ts)
  let ts ← take [.word "var",.word "nextIterResult",.eq,.word "firstIterResult",.semi] ts
  let ts ← shifting "iterResult" "nextIterResult" "finalIterResult" (← ret ts)
  pure (counter.isSome,← take [.rc,.semi] ts)

def counted (ts : Tokens) : Option ((Command × Expect) × Tokens) := do
  let ts ← head "x" "iterable" ts
  let (cmd,ts) := match assertion "x" ts with
    | some (n,tail) => (Command.compare n none,tail)
    | none => (.count,ts)
  let ts ← take [.rc] (← increment "i" ts)
  let (n,tail) ← assertion "i" ts
  pure ((cmd,.count n),tail)

def noCounter (ts : Tokens) : Option ((Command × Expect) × Tokens) := do
  match expectError ts with
  | some more =>
    let ts ← head "x" "iterable" more
    pure ((.empty,.throws),← take [.rc,.rc,.rp,.semi] ts)
  | none =>
    let ts ← head "x" "iterable" ts
    let (cmd,ts) := match poison ts with
      | some (err,tail) => (Command.fail err,tail)
      | none => (.empty,ts)
    pure ((cmd,.noChecks),← take [.rc] ts)

def nextTrial (declared : Bool) (ts : Tokens) : Option ((Bool × Task) × Tokens) := do
  let ts ← take [.word "firstIterResult",.eq] ts
  let (first,ts) ← shape ts
  let (first,ts) ← defineGetter first (← semi ts)
  let reset := if declared then take [.word "i",.eq,.number 0,.semi] ts
    else initializeVar "i" (.number 0) ts
  let ((body,check),tail) ← match reset with
    | some more => counted more
    | none => noCounter ts
  pure ((declared || reset.isSome,.loop ⟨.own .shift,first,body,check⟩),tail)

def repeated : Nat → Bool → Tokens → Option (List Task)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,declared,ts => do
    let ((declared,t),tail) ← nextTrial declared ts
    pure (t :: (← repeated n declared tail))

def proxyIterator (ts : Tokens) : Option (List Task) := do
  let ts ← take [.word "var",.word "nextResult",.eq,.lc,.word "value",.colon] ts
  let (v,ts) ← smallNumber ts
  let ts ← take [.comma,.word "done",.colon,.word "false",.rc,.semi,
    .word "var",.word "lastResult",.eq] ts
  let ts ← take [.word "var",.word "i",.semi,.word "var",.word "iterator",.eq]
    (← resultLiteral ts)
  let ts ← shifting "result" "nextResult" "lastResult" ts
  let ts ← take [.word "var",.word "proxiedIterator",.eq,.word "new",.word "Proxy",.lp,
    .word "iterator",.comma,.lc,.word "get",.colon,.word "function",.lp,.word "target",
    .comma,.word "name",.rp,.lc] ts
  let ts ← take [.word "target",.lb,.word "name",.rb,.semi,.rc,.rc,.rp,.semi] (← ret ts)
  let ts ← take [.word "proxiedIterator",.semi,.rc,.semi] (← ret (← iteratorMethod ts))
  let ((command,expected),[]) ← counted (← take [.word "i",.eq,.number 0,.semi] ts) | none
  let first := Shape.ordinary (.data (flag false)) (.data (.num v))
  pure [.loop ⟨.forwarded .shift,first,command,expected⟩]

end JsProof.Test262.ForOf.ResultAccess
