import Test262SmGeneratorObjectsReceiver
import Test262AsyncFromSyncSyntax

/-!
Two fully invoked function scopes with fixed bindings. Numeric yields, argument values and expectations come from the Script. A newline after yield falls outside the supported production.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorObjects
open Objects
open Values (Text Number Datum)
open GeneratorMeta (Method)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight numberToken textToken)
def lex := AsyncFromSync.lexAll

structure Program where
  n : Nat
  k : Nat
  expect : Bool
  tagName : Text
  nextLen : Nat
  returnLen : Nat
  throwLen : Nat
  sample : Datum
  args : Args
  deriving Lean.ToExpr, Repr

def small (ts : Tokens) : Option (Nat × Tokens) := do
  let (i,ts) ← numberToken ts
  guard (i ≤ 65535)
  pure (i,ts)

def generator (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "function",.word name,.lp,.rp,.lc,.word "function",.star,.word "g",
    .lp,.rp,.lc,.word "yield"] ts
  let (i,ts) ← small (← tight ts)
  pure (i,← take [.semi,.rc,.word "var",.word "iter",.eq,.word "g",.lp,.rp,.semi] ts)

def assertion (name : String) := take [.word "assert",.dot,.word name,.lp]
def same := assertion "sameValue"

def observed (m : Method) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "iter",.dot,.word m.name,.dot,.word "length",.comma] (← same ts)
  let (i,ts) ← small ts
  pure (i,← take [.rp,.semi] ts)

def member (name : String) (ts : Tokens) : Option Tokens := do
  take [.word "TypeError",.comma,.word "function",.lp,.rp,.lc,
        .word "iter",.dot,.word name,.dot,.word "call",.lp,.word "non_generator"]
      (← assertion "throws" ts)

def closeCall := take [.rp,.semi,.rc,.rp,.semi]

def withArgument (m : Method) (ts : Tokens) : Option (Datum × Tokens) := do
  let (i,ts) ← small (← take [.comma] (← member m.name ts))
  pure (.number (.ofNat i),← closeCall ts)

def testWith (arg : List Lexeme) :=
  take ([.word "TestNonGenerator",.lp] ++ arg ++ [.rp,.semi])

def parse (ts : Tokens) : Option Program := do
  let (n,ts) ← generator "TestGeneratorObject" ts
  let ts ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "iter",.rp,.comma,
    .word "g",.dot,.word "prototype",.rp,.semi] (← same ts)
  let (expect,ts) ← AsyncFromSync.booleanToken (← take [.word "iter",.word "instanceof",
    .word "g",.comma] (← same ts))
  let ts ← same (← take [.rp,.semi] ts)
  let (tagName,ts) ← textToken (← take [.word "String",.lp,.word "iter",.rp,.comma] ts)
  let ts ← assertion "compareArray" (← take [.rp,.semi] ts)
  let ts ← take [.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "iter",.rp,
    .comma,.lb,.rb,.rp,.semi] ts
  let ts ← take [.word "g",.lp,.rp,.comma,.word "iter",.rp,.semi,.rc,.word "TestGeneratorObject",
    .lp,.rp,.semi] (← assertion "notSameValue" ts)
  let (k,ts) ← generator "TestGeneratorObjectMethods" ts
  let (nextLen,ts) ← observed .next ts
  let (returnLen,ts) ← observed .leave ts
  let (throwLen,ts) ← observed .raise ts
  let ts ← take [.word "function",.word "TestNonGenerator",.lp,.word "non_generator",.rp,.lc] ts
  let ts ← closeCall (← member "next" ts)
  let (next,ts) ← withArgument .next ts
  let (leave,ts) ← withArgument .leave ts
  let (raise,ts) ← withArgument .raise ts
  let ts ← closeCall (← member "close" ts)
  let (sample,ts) ← small (← take [.rc,.word "TestNonGenerator",.lp] ts)
  let ts ← testWith [.lc,.rc] (← take [.rp,.semi] ts)
  let ts ← testWith [.word "function",.lp,.rp,.lc,.rc] ts
  let ts ← testWith [.word "g"] ts
  let ts ← testWith [.word "g",.dot,.word "prototype"] ts
  let [] ← take [.rc,.word "TestGeneratorObjectMethods",.lp,.rp,.semi] ts | none
  pure ⟨n,k,expect,tagName,nextLen,returnLen,throwLen,.number (.ofNat sample),⟨next,leave,raise⟩⟩

end JsProof.Test262.SmGeneratorObjects
