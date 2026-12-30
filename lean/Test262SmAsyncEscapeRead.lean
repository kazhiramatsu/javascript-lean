import Test262SmAsyncEscapePerform

/-!
The helper calls, including their spare eval reference, are mandatory. Only a name spelled with a Unicode escape is accepted at the two designated variable and property sites. No line break may split a return or an async arrow head.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncEscape
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def introHelper (ts : Tokens) : Option Tokens := do
  let u ← take [.word "function",.word "test",.lp,.word "code",.rp,.lc,
    .word "var",.word "unescaped",.eq,.word "code",.dot,.word "replace",.lp,
    .str mark,.comma,.str raw,.rp,.semi] ts
  let v ← take [.word "var",.word "escaped",.eq,.word "code",.dot,.word "replace",.lp,
    .str mark,.comma,.str escaped,.rp,.semi,.word "assert",.dot,.word "throws",.lp,
    .word "SyntaxError",.comma,.lp,.rp] u
  take [.arrow,.word "eval",.lp,.word "escaped",.rp,.rp,.semi,
    .word "eval",.lp,.word "unescaped",.rp,.semi,.rc] (←tight v)

def sites : Nat → Tokens → Option (List Text × Tokens)
  | 0,_ => none
  | n+1,⟨.word "test",_⟩::ts => do
    let (s,u) ← textToken (←take [.lp] ts)
    let (rest,t) ← sites n (←take [.comma,.word "eval",.rp,.semi] u)
    pure (s::rest,t)
  | _+1,ts => some ([],ts)

def invalidCase (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp,.rp] ts
  let (s,t) ← textToken (←take [.arrow,.word "eval",.lp] (←tight t))
  pure (s,←take [.rp,.rp,.semi] t)

structure Endings where
  start : Nat
  startExpected : Nat
  method : Nat
  methodExpected : Nat
  replacement : Nat
  callExpected : Nat
  finalKind : Text
  deriving Repr, Lean.ToExpr

structure Program where
  examples : List Text
  keywordAwait : Text
  escapedAwait : Text
  values : Endings
  deriving Repr, Lean.ToExpr

def returnValue (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken (←tight (←take [.lp,.rp,.lc,.word "return"] ts))
  pure (n,←take [.semi,.rc] t)

def comparison (arg : List Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let u ← take ([.word "assert",.dot,.word "sameValue",.lp] ++ arg ++ [.comma]) ts
  let (n,t) ← numberToken u
  pure (n,←take [.rp,.semi] t)

def parseEnd (ts : Tokens) : Option Endings := do
  let (start,t) ← numberToken (←take [.word "var",.word "async",.eq] ts)
  let (n,t) ← comparison [word "async" true] (←take [.semi] t)
  let (method,t) ← returnValue (←take [.word "var",.word "obj",.eq,.lc,word "async" true] t)
  let (m,t) ← comparison [.word "obj",.dot,.word "async",.lp,.rp] (←take [.rc,.semi] t)
  let (replacement,t) ← returnValue (←take [.word "async",.eq,.word "function"] t)
  let u ← take [.semi,.word "var",.word "z",.eq,.word "async",.lp,.word "obj",.rp,.semi] t
  let (z,u) ← comparison [.word "z"] u
  let v ← take [.word "var",.word "w",.eq,.word "async"] u
  let w ← take [.lp,.word "obj",.rp] (←tight v)
  let (text,rest) ← textToken (←take [.arrow,.lc,.rc,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word "typeof",.word "w",.comma] (←tight w))
  let [] ← take [.rp,.semi] rest | none
  pure ⟨start,n,method,m,replacement,z,text⟩

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← sites 48 (←introHelper ts)
  let (kw,t) ← invalidCase t
  let (esc,t) ← invalidCase t
  pure ⟨xs,kw,esc,←parseEnd t⟩

end JsProof.Test262.SmAsyncEscape
