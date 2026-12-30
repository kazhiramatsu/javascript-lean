import Test262AsyncFromSyncSyntax

/-!
Read all constructors, the nested ordinary function, the inherited setter and the complete assertion arguments. Only bounded natural literals are admitted. Preserve the no-line-terminator constraints after throw and return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassEntry
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken tight numberToken)
open JsProof.Values (Text)

abbrev lex := AsyncFromSync.lexAll

inductive Program where
  | strict
  | define (value result : Nat)
  | write (typeof : Text) (value result : Nat)
  deriving Lean.ToExpr, Repr, DecidableEq

def integer (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken ts
  guard (n ≤ 65535)
  pure (n,ts)

def strictCode (ts : Tokens) : Option Program := do
  let ts ← take [.word "class",.word "C",.lc,.word "constructor",.lp,.rp,.lc,
    .word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.word "function",
    .lp,.rp,.lc,.word "nonExistingBinding",.eq,.number 42,.semi,.rc,.rp,.semi,.rc,.rc] ts
  let [] ← take [.word "new",.word "C",.lp,.rp,.semi] ts | none
  pure .strict

def defineCode (ts : Tokens) : Option Program := do
  let ts ← take [.word "function",.word "B",.lp,.rp,.lc,.rc,.word "B",.dot,
    .word "prototype",.eq,.lc,.word "constructor",.colon,.word "B",.comma,
    .word "set",.word "m",.lp,.word "v",.rp,.lc,.word "throw"] ts
  let ts ← take [.word "Error",.lp,.rp,.semi,.rc,.rc,.semi,.word "class",.word "C",
    .word "extends",.word "B",.lc,.word "m",.lp,.rp,.lc,.word "return"] (← tight ts)
  let (n,ts) ← integer (← tight ts)
  let ts ← take [.semi,.rc,.rc,.word "assert",.dot,.word "sameValue",.lp,.word "new",
    .word "C",.lp,.rp,.dot,.word "m",.lp,.rp,.comma] ts
  let (expected,ts) ← integer ts
  let (_,ts) ← textToken (← take [.comma] ts)
  let [] ← take [.rp,.semi] ts | none
  pure (.define n expected)

def writeCode (ts : Tokens) : Option Program := do
  let ts ← take [.word "class",.word "A",.lc,.word "constructor",.lp,.rp,.lc,
    .word "super",.dot,.word "toString",.lp,.rp,.semi,.rc,.word "dontDoThis",
    .lp,.rp,.lc,.word "super",.dot,.word "makeBugs",.eq] ts
  let (n,ts) ← integer ts
  let ts ← take [.semi,.rc,.rc,.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word "A",.comma] ts
  let (label,ts) ← textToken ts
  let ts ← take [.rp,.semi,.word "var",.word "a",.eq,.word "new",.word "A",.lp,.rp,
    .semi,.word "a",.dot,.word "dontDoThis",.lp,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "a",.dot,.word "makeBugs",.comma] ts
  let (expected,ts) ← integer ts
  let [] ← take [.rp,.semi] ts | none
  pure (.write label n expected)

def parse : Tokens → Option Program
  | ts@(⟨.word "class",_⟩::⟨.word "C",_⟩::_) => strictCode ts
  | ts@(⟨.word "class",_⟩::_) => writeCode ts
  | ts => defineCode ts

end JsProof.Test262.ClassEntry
