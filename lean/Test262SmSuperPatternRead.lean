import Test262SmSuperAbsentCatch
import Test262SmArrayTargetCreate
import ObjectSuperStore
import ObjectAssignmentClose

/-!
Require both setter bodies, both distinct destructuring target spellings and both calls. Read the assertion arguments separately from the two source array entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPattern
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

open SmSuperDelete (install installed Installed)

abbrev lex := SmSuperSpread.lex

structure Program where
  parent : String
  child : String
  expectedN : Nat
  expectedS : Text
  minutes : Nat
  label : Text
  deriving Lean.ToExpr

def validName (x : String) := !(["seenValues","testArr","d"].contains x)
def openSetter (b field : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word b,.dot,.word "prototype",
    .comma,.str (ascii field),.comma,.lc,.word "set",.lp,.word "x",.rp,.lc] ts
  take [.word "x",.comma] (← SmSuperDelete.same t)

def closeSetter (t : Tokens) := do
  let t ← finish (← take [.word "seenValues",.dot,.word "push",.lp,.word "x",.rp]
    (← SmSuperDelete.endCheck t))
  finish (← take [.rc,.rc,.rp] t)

def member (ts : Tokens) (computed : Bool) (k : String) :=
  if computed then take [.word "super",.lb,.str (ascii k),.rb] ts
  else take [.word "super",.dot,.word k] ts

def block (t : Tokens) (m : String) (computed : Bool) := do
  let t ← finish (← take [.word "this",.dot,.word "prepForTest",.lp,.rp]
    (← SmSuperDelete.method m t))
  let t ← member (← take [.lb] t) computed "minutes"
  let t ← member (← take [.comma] t) computed "intendent"
  let t ← finish (← take [.rb,.eq,.word "testArr"] t)
  take [.rc] (← finish (← take [.word "this",.dot,.word "testAsserts",.lp,.rp] t))

def invoke (t : Tokens) (m : String) := do
  finish (← take [.word "d",.dot,.word m,.lp,.rp] t)

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← cls (← take [.word "class"] ts)
  guard (validName b)
  let t ← finish (← take [.rc,.rc,.word "let",.word "seenValues"]
    (← SmSuperDelete.ctor (← take [.lc] t)))
  let (n,t) ← number (← openSetter b "minutes" t)
  let (s,t) ← textToken (← openSetter b "intendent" (← closeSetter t))
  let (m,t) ← number (← take [.word "const",.word "testArr",.eq,.lb] (← closeSetter t))
  let (l,t) ← textToken (← take [.comma] t)
  let (d,t) ← SmSuperDelete.extend b (← finish (← take [.rb] t))
  guard (validName d)
  let t ← SmSuperDelete.method "prepForTest" (← take [.rc] (← SmSuperDelete.superCall t))
  let t ← finish (← take [.word "seenValues",.eq,.lb,.rb] t)
  let t ← SmSuperDelete.method "testAsserts" (← take [.rc] t)
  let t ← finish (← take [.word "assert",.dot,.word "compareArray",.lp,.word "seenValues",
    .comma,.word "testArr",.rp] t)
  let t ← block (← take [.rc] t) "testProps" false
  let t ← block t "testElems" true
  let t ← SmSuperDelete.newCall d (← take [.rc,.word "let",.word "d",.eq] t)
  let [] ← invoke (← invoke t "testProps") "testElems" | none
  pure ⟨b,d,n,s,m,l⟩

end JsProof.Test262.SmSuperPattern
