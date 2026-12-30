import Test262SmSuperHomeRealm
import Test262SmSuperAccessEval
import Test262SmSuperSelectRead
import Test262SmSuperUpdateLaw

/-!
Separate source arguments and expectations. Treat direct eval arguments as cooked Text and leave the inner parse to the checked semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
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

abbrev lex := SmSuperSpread.lex

structure Access where
  reader : Text
  writer : Text
  a : Nat
  checkA : Nat
  checkB : Nat
  b : Nat
  finalB : Nat
  deriving Lean.ToExpr

structure Args where
  a : Nat
  b : Nat
  c : Nat
  deriving Lean.ToExpr, DecidableEq

structure Exercise where
  claims : Args
  failM : Text
  failG : Text
  failS : Text
  spread : Args
  program : Text
  captured : Args
  after : Nat
  deriving Lean.ToExpr

inductive Program where
  | getters (a : Access)
  | exercise (p : Exercise)
  deriving Lean.ToExpr

def finishLine (xs : List Lexeme) (t : Tokens) := do finish (← take xs t)
def returned (t : Tokens) := do tight (← take [.word "return"] t)
def setter (field arg : String) := take [.word "set",.word field,.lp,.word arg,.rp,.lc]
def getter (field : String) (t : Tokens) := do method field (← take [.word "get"] t)

def testValue (field : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "this",.dot,.word field,.comma] (← same t))
  pure (n,← endCheck t)
def setValue (field : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "this",.dot,.word field,.eq] t)
  pure (n,← finish t)

def child := SmSuperHome.child [.word "class",.word "derived"] "base"
def callGet := finishLine [.word "super",.dot,.word "getValue",.lp,.rp]
def callSet := finishLine [.word "super",.dot,.word "setValue",.lp,.word "v",.rp]
def callOne (name : String) := finishLine [.word "derivedInstance",.dot,.word name,.lp,.rp]

def basic (ts : Tokens) : Option Program := do
  let t ← method "getValue" (← SmSuperHome.parent "base" ts)
  let t ← finishLine [.word "this",.dot,.word "_prop"] (← returned t)
  let t ← take [.rc,.word "setValue",.lp,.word "v",.rp,.lc] t
  let t ← finishLine [.word "this",.dot,.word "_prop",.eq,.word "v"] t
  let t ← child (← take [.rc,.rc] t)
  let t ← callGet (← returned (← getter "a" t))
  let t ← callSet (← setter "a" "v" (← take [.rc] t))
  let (rd,t) ← SmSuperAccess.evalArg (← returned (← getter "b" (← take [.rc] t)))
  let (wr,t) ← SmSuperAccess.evalArg (← setter "b" "v" (← take [.rc] (← finish t)))
  let t ← method "test" (← take [.rc] (← finish t))
  let (x,t) ← setValue "a" t
  let (a,t) ← testValue "a" t
  let (b,t) ← testValue "b" t
  let (y,t) ← setValue "b" t
  let (c,t) ← testValue "b" t
  let t ← SmSuperDelete.newCall "derived" (← take [.rc,.rc,.word "var",.word "derivedInstance",.eq] t)
  let [] ← callOne "test" t | none
  pure (.getters ⟨rd,wr,x,a,b,y,c⟩)

def three (t : Tokens) : Option (Args × Tokens) := do
  let (x,t) ← number t
  let (y,t) ← number (← take [.comma] t)
  let (z,t) ← number (← take [.comma] t)
  pure (⟨x,y,z⟩,t)

def firstArg (t : Tokens) : Option (Args × Tokens) := do
  let (args,t) ← three (← take [.word "super",.dot,.word "method",.lp] t)
  pure (args,← take [.rp] t)

def inc (t : Tokens) := do
  take [.increment] (← tight (← take [.word "super",.dot,.word "prop"] t))

def receiver (t : Tokens) := do
  endCheck (← take [.word "this",.comma,.word "derivedInstance"] (← same t))
def mark (field : String) (t : Tokens) := do
  finishLine [.word "this",.dot,.word field,.eq,.word "true"] (← receiver t)
def expectArg (id : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word id,.comma] (← same t))
  pure (n,← endCheck t)

def base (ts : Tokens) : Option (Args × Tokens) := do
  let t ← SmSuperHome.parent "base" (← finishLine [.word "let",.word "derivedInstance"] ts)
  let t ← take [.word "method",.lp,.word "a",.comma,.word "b",.comma,.word "c",.rp,.lc] t
  let (x,t) ← expectArg "a" (← mark "methodCalled" t)
  let (y,t) ← expectArg "b" t
  let (z,t) ← expectArg "c" t
  let t ← mark "getterCalled" (← getter "prop" (← take [.rc] t))
  let t ← finishLine [.word "this",.dot,.word "_prop"] (← returned t)
  let t ← mark "setterCalled" (← setter "prop" "val" (← take [.rc] t))
  let t ← finishLine [.word "this",.dot,.word "_prop",.eq,.word "val"] t
  pure (⟨x,y,z⟩,← take [.rc,.rc] t)

end JsProof.Test262.SmSuperEval
