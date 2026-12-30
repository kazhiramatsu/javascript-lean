import Test262SmSuperRefusalLaw
import Test262SmSuperSpreadArray
import Test262SmClassLoopRepeat

/-!
Read both loops to end of Script, preserving all object and array data, the two lexical counters and every expected operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperIteration
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

abbrev lex := SmSuperSpread.lex

structure Program where
  cls : String
  left : Nat
  right : Nat
  lastKey : Text
  keysCount : Nat
  first : Nat
  second : Nat
  lastValue : Nat
  valuesCount : Nat
  deriving Lean.ToExpr

def prelude (t : Tokens) := do
  let t ← finish (← take [.word "let",.word "hits",.eq,.number 0] t)
  take [.word "for",.lp,.word "super"] t

def startBody (t : Tokens) := do
  let t ← take [.rp,.word "hits"] t
  let t ← finish (← take [.increment] (← tight t))
  take [.word "this",.dot,.word "prop",.comma] (← SmSuperDelete.same t)

def count (t : Tokens) : Option (Nat × Tokens) := do
  let t ← SmSuperDelete.same (← SmSuperDelete.endCheck t)
  let (n,t) ← number (← take [.word "hits",.comma] t)
  pure (n,← SmSuperDelete.endCheck t)

def parse (t : Tokens) : Option Program := do
  let (x,t) ← cls (← take [.word "class"] t)
  let t ← prelude (← SmSuperDelete.ctor (← take [.lc] t))
  let (a,t) ← number (← take [.dot,.word "prop",.word "in",.lc,.word "prop1",.colon] t)
  let (b,t) ← number (← take [.comma,.word "prop2",.colon] t)
  let (key,t) ← textToken (← startBody (← take [.rc] t))
  let (nk,t) ← count t
  let t ← SmSuperDelete.newCall x (← take [.rc,.rc] t)
  let t ← prelude (← take [.lp,.lc,.word "testForOf",.lp,.rp,.lc] t)
  let (a',t) ← number (← take [.lb,.str (ascii "prop"),.rb,.word "of",.lb] t)
  let (b',t) ← number (← take [.comma] t)
  let (last,t) ← number (← startBody (← take [.rb] t))
  let (nv,t) ← count t
  let [] ← finish (← take [.rc,.rc,.rp,.dot,.word "testForOf",.lp,.rp] t) | none
  pure ⟨x,a,b,key,nk,a',b',last,nv⟩

end JsProof.Test262.SmSuperIteration
