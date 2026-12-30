import Test262SmSuperHomeMethod
import Test262SmTargetCallRead

/-!
Read the two distinct parent constructors and the finite sequence of anonymous derived classes. The number of rebindings and both UTF-16 payloads are source data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDepth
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
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
abbrev lex := SmTargetCall.lex

structure Program where
  label : Text
  rounds : Nat
  expected : Text
  deriving Lean.ToExpr

def line (xs : List Lexeme) (t : Tokens) := do finish (← take xs t)
def beginMethod := method "testChain"
def writeFlag (name : String) := line [.word "this",.dot,.word name,.eq,.word "true"]
def above := line [.word "super",.dot,.word "testChain",.lp,.rp]
def assertFlag (obj name : String) (t : Tokens) := do
  endCheck (← take [.word obj,.dot,.word name,.comma,.word "true"] (← same t))
def test (t : Tokens) := do
  let t ← above (← beginMethod t)
  let t ← assertFlag "this" "middleCalled" t
  take [.rc,.rc] (← assertFlag "this" "baseCalled" t)
def invoke := line [.lp,.rp,.dot,.word "testChain",.lp,.rp]
def first (ts : Tokens) := do
  let t ← writeFlag "baseCalled" (← beginMethod (← SmSuperHome.parent "base" ts))
  let t ← SmSuperHome.child [.word "class",.word "middle"] "base" (← take [.rc,.rc] t)
  let t ← above (← writeFlag "middleCalled" (← beginMethod t))
  let t ← test (← SmSuperHome.child [.word "class",.word "derived"] "middle" (← take [.rc,.rc] t))
  invoke (← take [.word "new",.word "derived"] t)

def alternate (ts : Tokens) := do
  let t ← take [.word "function",.word "bootlegMiddle",.lp,.rp,.lc,.rc] ts
  let t ← line [.word "bootlegMiddle",.dot,.word "prototype",.eq,
    .word "middle",.dot,.word "prototype"] t
  invoke (← test (← SmSuperHome.child [.word "new",.word "class"] "bootlegMiddle" t))

def linkParent (lhs : List Lexeme) (parent : String) (t : Tokens) := do
  finish (← take [.rc] (← SmSuperHome.child (lhs ++ ([.word "chain",.eq,.word "class"] : List Lexeme)) parent t))
def blocked := ["base","middle","derived","bootlegMiddle","chain","inst","assert"]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "base",.dot,.word "prototype",.dot,.word "x",.eq] (← alternate (← first ts))
  let (v,t) ← textToken t
  let t ← linkParent [.word "let"] "base" (← finish t)
  let (name,n,t) ← counter t
  guard (!blocked.contains name)
  let (_,t) ← loopHead (some (name,n)) blocked t
  let t ← linkParent [] "chain" t
  let t ← line [.word "let",.word "inst",.eq,.word "new",.word "chain",.lp,.rp] t
  let t ← line [.word "inst",.dot,.word "testChain",.lp,.rp] t
  let t ← assertFlag "inst" "baseCalled" t
  let (e,t) ← textToken (← take [.word "inst",.dot,.word "x",.comma] (← same t))
  let [] ← endCheck t | none
  pure ⟨v,n,e⟩

end JsProof.Test262.SmSuperDepth
