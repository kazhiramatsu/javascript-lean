import Test262SmStrictPutAction
import Test262FunctionNewRealm
import ObjectArrayLiteral
import ObjectArrayEdit
import ObjectCreate

/-!
Both constructor branches and both Object.create parents are required in source order. Semicolon insertion is allowed after the array creation and the conditional assignment, but never between return and its member expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLength
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmStrictReceiver (Store calls constructors)
open SmStrictPut (same assignment)
open Assign (lengthKey indexKey)


abbrev lex := SmGeneratorSyntax.lex

structure SetLength where
  written : Nat
  expected : Nat
  deriving Repr,Lean.ToExpr

structure Program where
  element : Text
  own : Nat
  inherited : Nat
  slowify : Nat
  throughInstance : SetLength
  throughPrototype : SetLength
  deriving Repr,Lean.ToExpr

def probe (b : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken (← take [.word "test",.lp,.word b,.rp,.comma] (← same ts))
  pure (n,← take [.rp,.semi] t)

def useParent (argument : List Lexeme) (ts : Tokens) : Option (SetLength × Tokens) := do
  let t ← take [.word "var",.word "b",.eq,.word "Object",.dot,.word "create",.lp] ts
  let (n,t) ← numberToken (← take [.rp,.semi,.word "b",.dot,.word "length",.eq] (← take argument t))
  let (v,t) ← numberToken (← take [.word "b",.dot,.word "length",.comma] (← same (← take [.semi] t)))
  pure (⟨n,v⟩,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "test",.lp,.word "makeNonArray",.rp,.lc,.word "function",
    .word "C",.lp,.rp,.lc,.rc,.word "C",.dot,.word "prototype",.eq,.lb,.rb] ts
  let t ← take [.word "if",.lp,.word "makeNonArray",.rp,.word "C",.dot,
    .word "prototype",.dot,.word "constructor",.eq,.word "C"] (← finish t)
  let (s,t) ← textToken (← take [.word "var",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi,
    .word "c",.dot,.word "push",.lp] (← finish t))
  let t ← take [.word "c",.dot,.word "length"] (← tight (← take [.rp,.semi,.word "return"] t))
  let (x,t) ← probe "true" (← take [.rc] (← finish t))
  let (y,t) ← probe "false" t
  let (extra,t) ← numberToken (← take [.word "var",.word "a",.eq,.lb,.rb,.semi,.word "a",.dot,
    .word "slowify",.eq] t)
  let (a,t) ← useParent [.word "a"] (← take [.semi] t)
  let (b,[]) ← useParent [.word "Array",.dot,.word "prototype"] t | none
  pure ⟨s,x,y,extra,a,b⟩

end JsProof.Test262.SmStrictLength
