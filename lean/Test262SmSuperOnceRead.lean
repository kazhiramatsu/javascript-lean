import Test262SmSuperOnceBase
import Test262SmClassLoopRepeat

/-!
Use the actual base function declaration, distinct class bindings, lexical this probe, counted loop and catch. Require exact assertion operands, super calls and statement boundaries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOnce
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

abbrev lex := SmStrictRebind.lex
abbrev scheme := SmStrictRebind.scheme
abbrev piece := SmStrictRebind.piece

inductive Test where
  | before (inside outside : Nat)
  | twice
  | loop (n : Nat)
  | caught (outside : Nat)
  deriving Lean.ToExpr

structure Case where
  name : String
  body : Test
  deriving Lean.ToExpr

structure Program where
  base : String
  value : Nat
  tests : List Case
  deriving Lean.ToExpr

def number := SmSuperDispatch.number
def id := SmClassArrow.id
def ctor := take [.word "super",.lp,.rp,.semi]
def compare := take [.word "assert",.dot,.word "sameValue",.lp]
def expect (ts : Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,.lp,.rp] ts
  take [.arrow] (← tight t)

def prop (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.dot,.word "prop",.comma] ts)
  pure (n,← take [.rp,.semi] t)

def finalRead (name : String) (ts : Tokens) := do
  prop (← take [.word "new",.word name,.lp,.rp] (← compare (← take [.rc,.rc] ts)))

def finalThrow (name : String) (ts : Tokens) := do
  take [.word "new",.word name,.lp,.rp,.rp,.semi] (← expect (← take [.rc,.rc] ts))

def check (x : String) (ts : Tokens) : Option (Test × Tokens) := do
  if let some t := expect ts then
    let t ← ctor (← take [.word "this",.rp,.semi] t)
    let (n,t) ← prop (← take [.word "this"] (← compare t))
    let (m,t) ← finalRead x t
    return (.before n m,t)
  if let some t := take [.word "for",.lp,.word "let",.word "i",.eq,.number 0,
      .semi,.word "i",SmStrictRebind.less] ts then
    let (n,t) ← number t
    let t ← take [.increment,.rp,.lc] (← tight (← take [.semi,.word "i"] t))
    let t ← take [.rc] (← ctor t)
    return (.loop n,← finalThrow x t)
  let t ← ctor ts
  if let some t := ctor t then
    return (.twice,← finalThrow x t)
  let t ← ctor (← take [.word "try",.lc] t)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.rc] t
  let (n,t) ← finalRead x t
  pure (.caught n,t)

def casesFrom (base : String) : Nat → List String → Tokens → Option (List Case)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,seen,ts => do
    let (x,t) ← id (← take [.word "class"] ts)
    guard (!seen.contains x)
    let t ← take [.word "extends",.word base,.lc,.word "constructor",.lp,.rp,.lc] t
    let (test,t) ← check x t
    pure (⟨x,test⟩::(← casesFrom base n (x::seen) t))

def parse (ts : Tokens) : Option Program := do
  let (base,t) ← id (← take [.word "function"] ts)
  let (n,t) ← number (← take [.lp,.rp,.lc,.word "this",.dot,.word "prop",.eq] t)
  let tests ← casesFrom base 16 [base] (← take [.semi,.rc] t)
  guard (!tests.isEmpty)
  pure ⟨base,n,tests⟩

end JsProof.Test262.SmSuperOnce
