import Test262SmSuperPatternRound
import ObjectCallbackFrames

/-!
Keep the class, lexical arrow, moved method, Call and per-iteration anonymous class expression distinct. Read the two return values and both assertion entries independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperHome
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

abbrev lex := SmSuperSpread.lex
open SmSuperDelete (same endCheck ctor superCall method newCall)

structure Program where
  primitive : Text
  first : Text
  second : Text
  expected1 : Text
  expected2 : Text
  deriving Lean.ToExpr

def parent (name : String) (t : Tokens) : Option Tokens := do
  take [.rc] (← ctor (← take [.word "class",.word name,.lc] t))

def child (prefixTokens : List Lexeme) (name : String) (t : Tokens) : Option Tokens := do
  let t ← take prefixTokens t
  take [.rc] (← superCall (← ctor (← take [.word "extends",.word name,.lc] t)))

def baseMethod (t : Tokens) : Option Tokens := do
  let t ← take [.word "test",.lp,.word "expectedThis",.rp,.lc] (← parent "base" t)
  let t ← endCheck (← take [.word "this",.comma,.word "expectedThis"] (← same t))
  take [.rc,.rc] t

def inherited (field : List Lexeme) (t : Tokens) : Option Tokens := do
  let t ← take field t
  let t ← take [.lp,.word "expected",.rp,.lc,.word "super",.dot,.word "test",
    .lp,.word "expected",.rp] t
  take [.rc] (← finish t)

def derivedMethods (ts : Tokens) : Option Tokens := do
  let t ← child [.word "class",.word "derived"] "base" (← baseMethod ts)
  let t ← inherited [.word "test"] t
  let t ← tight (← take [.word "return"] (← method "testArrow" t))
  let t ← SmSuperAccess.arrow (← take [.lp] t)
  let t ← finish (← take [.word "super",.dot,.word "test",.lp,.word "this",.rp,.rp] t)
  let t ← inherited [.lb,.str (ascii "testCPN"),.rb] (← take [.rc] t)
  take [.rc] t

def direct (x m : String) (t : Tokens) := do
  finish (← take [.word x,.dot,.word m,.lp,.word x,.rp] t)

def letHead (n : String) := take [.word "let",.word n,.eq]

def viaCall (x : String) (t : Tokens) := do
  finish (← take [.word "derivedInstance",.dot,.word "test",.dot,.word "call",
    .lp,.word x,.comma,.word x,.rp] t)

def invocations (ts : Tokens) : Option (Text × Tokens) := do
  let t ← newCall "derived" (← letHead "derivedInstance" ts)
  let t ← direct "derivedInstance" "testCPN" (← direct "derivedInstance" "test" t)
  let t ← finish (← take [.lc,.word "test",.colon,.word "derivedInstance",.dot,.word "test",.rc]
    (← letHead "obj" t))
  let t ← finish (← take [.word "derivedInstance",.dot,.word "test"]
    (← letHead "testSolo" (← direct "obj" "test" t)))
  let t ← finish (← take [.word "testSolo",.lp,.word "undefined",.rp] t)
  let t ← finish (← take [.lc,.rc] (← letHead "anotherObject" t))
  let (s,t) ← textToken (← letHead "strThis" (← viaCall "anotherObject" t))
  let t ← finish (← take [.word "derivedInstance",.dot,.word "testArrow",.lp,.rp]
    (← letHead "arrowTest" (← viaCall "strThis" (← finish t))))
  pure (s,← finish (← take [.word "arrowTest",.lp,.rp] t))

def constantMethod (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← method "test" (← parent name ts)
  let (s,t) ← textToken (← tight (← take [.word "return"] t))
  pure (s,← take [.rc,.rc] (← finish t))

def loop (t : Tokens) : Option Tokens := do
  let t ← finish (← take [.lb,.rb] (← letHead "animals" t))
  let t ← take [.word "for",.lp,.word "let",.word "exprBase",.word "of",.lb,
    .word "base1",.comma,.word "base2",.rb,.rp] t
  let t ← method "test" (← child [.word "new",.word "class"] "exprBase" t)
  let t ← finish (← take [.word "animals",.dot,.word "push",.lp,.word "super",.lb,
    .str (ascii "test"),.rb,.lp,.rp,.rp] t)
  finish (← take [.rc,.rc,.lp,.rp,.dot,.word "test",.lp,.rp] t)

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← invocations (← derivedMethods ts)
  let (x,t) ← constantMethod "base1" t
  let (y,t) ← constantMethod "base2" t
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "animals",.comma,.lb]
    (← loop t)
  let (a,t) ← textToken t
  let (b,t) ← textToken (← take [.comma] t)
  let [] ← finish (← take [.rb,.rp] t) | none
  pure ⟨s,x,y,a,b⟩

end JsProof.Test262.SmSuperHome
