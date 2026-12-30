import Test262SmClassLoopHarness
import Test262ClassReturnConstruct
import Test262SmStrictRebindRead
import NumberOrder

/-!
A single closed class, optional forwarding function and exact induction variable. Preserve no-LineTerminator restrictions on return expressions, throw, postfix ++ and =>. A forwarded constructor reference is distinct from a newly allocated arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLoop
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open Classes.Derived (Answer State Why ErrorKind Exit)

open SmIntrinsicError (Kind Checked Ready next)
open TryCatch (World)


abbrev lex := SmStrictRebind.lex
abbrev scheme := SmStrictRebind.scheme
abbrev piece := SmStrictRebind.piece

inductive Body where
  | falls | returnsUndefined | returnsNull | object | reads
  deriving Lean.ToExpr

inductive Via where
  | arrow | intermediate
  deriving Lean.ToExpr

inductive Expect where
  | throws (error : SmIntrinsicError.Kind) (via : Via)
  | result
  deriving Lean.ToExpr

structure Program where
  body : Body
  bound : Nat
  expect : Expect
  deriving Lean.ToExpr

def body : Tokens → Option (Body × Tokens)
  | ⟨.rc,_⟩::t => some (.falls,t)
  | ⟨.word "return",_⟩::t => do
    let t ← tight t
    if let some r := take [.word "undefined",.semi,.rc] t then return (.returnsUndefined,r)
    if let some r := take [.word "null",.semi,.rc] t then return (.returnsNull,r)
    pure (.object,← take [.lc,.rc,.semi,.rc] t)
  | t => do
    let (_,t) ← textToken (← take [.word "new",.word "Test262Error",.lp]
      (← tight (← take [.word "this",.semi,.word "throw"] t)))
    pure (.reads,← take [.rp,.semi,.rc] t)

def error : Tokens → Option (SmIntrinsicError.Kind × Tokens)
  | ⟨.word "ReferenceError",_⟩::t => some (.reference,t)
  | ⟨.word "TypeError",_⟩::t => some (.typeError,t)
  | _ => none

def make := take [.word "new",.word "foo",.lp,.rp]

def loopBody (wrapper : Bool) (ts : Tokens) : Option Expect := do
  if !wrapper then
    if let some rest := make ts then
      let [] ← take [.semi] rest | none
      return .result
  let (k,t) ← error (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let t ← take [.comma] t
  let (via,t) ← if wrapper then do pure (Via.intermediate,← take [.word "intermediate"] t)
    else do
      let t ← take [.arrow] (← tight (← take [.lp,.rp] t))
      pure (Via.arrow,← make t)
  let [] ← take [.rp,.semi] t | none
  pure (.throws k via)

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← body (← take [.word "class",.word "foo",.word "extends",.word "null",
    .lc,.word "constructor",.lp,.rp,.lc] ts)
  let t ← take [.rc] t
  let wrapper := take [.word "function",.word "intermediate",.lp,.rp,.lc,.word "new",
    .word "foo",.lp,.rp,.semi,.rc] t
  let (n,t) ← numberToken (← take [.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",SmStrictRebind.less] (wrapper.getD t))
  let t ← take [.increment,.rp] (← tight (← take [.semi,.word "i"] t))
  pure ⟨b,n,← loopBody wrapper.isSome t⟩

end JsProof.Test262.SmClassLoop
