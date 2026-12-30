import Test262SmSuperSelectRead
import Test262SmSuperHomeMethod
import Test262SmSuperUpdateLaw
import ObjectUpdateProperty
import ObjectDelete

/-!
Keep the uninvoked arrow argument distinct from all immediately invoked arrows. Every statement, including every prototype mutation, accessor installation and assertion, must be consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSequence
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDispatch (Changed update_iff number)

open SmSuperDelete (ctor superCall method setNull same endCheck newCall)
open SmSuperAccess (arrow)
def plusEq := Lexeme.word "#+="
def piece (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '+','='::more => some (.symbol plusEq,more)
  | _,_ => SmGeneratorSyntax.piece line c cs
def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Program where
  result : Nat
  expectedFirst : Nat
  expectedSecond : Nat
  expectedProp : Nat
  expectedZero : Nat
  pig : Text
  getter : Text
  horse : Text
  suffix : Text
  observed : Bool
  summary : Text
  deriving Lean.ToExpr

def endLine (xs : List Lexeme) (t : Tokens) : Option Tokens := do
  finish (← take xs t)

def nextMethod (name : String) (t : Tokens) := do method name (← take [.rc] t)
def quoted (msg : String) := Lexeme.str (ascii msg)
def receiverCheck (field : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "this",.dot,.word field,.comma] (← same t))
  pure (n,← endCheck t)

def defs (t : Tokens) : Option Tokens := do
  let t ← method "method" (← SmSuperHome.parent "base" t)
  let t ← tight (← take [.word "this",.dot,.word "methodCalled"] t)
  let t ← take [.rc,.rc,.word "class",.word "derived",.word "extends",.word "base",.lc]
    (← endLine [.increment] t)
  let t ← endLine [.word "this",.dot,.word "methodCalled",.eq,.number 0] (← superCall (← ctor t))
  let t ← endLine [.word "super",.lb,.word "ruin",.lp,.rp,.rb] (← nextMethod "testElem" t)
  let t ← endLine [.word "super",.dot,.word "method",.lp,.word "ruin",.lp,.rp,.rp]
    (← nextMethod "testProp" t)
  let t ← take [.word "super",.dot,.word "method",.lp] (← nextMethod "testPropCallDeleted" t)
  let t ← endLine [.word "delete",.word "base",.dot,.word "prototype",.dot,.word "method",.rp]
    (← arrow t)
  endLine [.word "super",.lb,quoted "prop",.rb,.eq,.word "ruin",.lp,.rp]
    (← nextMethod "testElemAssign" t)

def assignment (t : Tokens) : Option (Nat × Tokens) := do
  let t ← endLine [.word "let",.word "x",.eq,quoted "prop1"] (← nextMethod "testAssignElemPropValChange" t)
  let t ← arrow (← take [.word "super",.lb,.word "x",.rb,.eq,.lp] t)
  let t ← endLine [.lp,.word "x",.eq,quoted "prop2",.comma,.number 0,.rp,.rp,.lp,.rp] t
  let (z,t) ← receiverCheck "prop1" t
  let t ← endCheck (← take [.word "this",.dot,.word "prop2",.comma,.word "undefined"] (← same t))
  pure (z,t)

def define (field : String) (t : Tokens) :=
  take [.word "Object",.dot,.word "defineProperty",.lp,.word "base",.dot,.word "prototype",
    .comma,quoted field,.comma,.lc,.word "configurable",.colon,.word "true",.comma] t

def poison (t : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← textToken (← tight (← take [.word "throw"] (← method "set" t)))
  pure (v,← endLine [.rc,.rc,.rp] (← finish t))

def deletes (field : String) := take [.word "delete",.word "base",.dot,.word "prototype",.dot,.word field]

def simple (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← poison (← define "piggy" (← nextMethod "testAssignProp" t))
  let t ← arrow (← take [.word "super",.dot,.word "piggy",.eq,.lp] t)
  pure (s,← endLine [.rp,.lp,.rp] (← deletes "piggy" t))

def inner (t : Tokens) : Option (Text × Text × Text × Bool × Text × Tokens) := do
  let t ← endLine [.word "let",.word "getterCalled",.eq,.word "false"]
    (← nextMethod "testCompoundAssignProp" t)
  let t ← method "get" (← define "horse" t)
  let t ← endLine [.word "getterCalled",.eq,.word "true"] t
  let (s,t) ← textToken (← tight (← take [.word "return"] t))
  let (bad,t) ← poison (← take [.rc,.comma] (← finish t))
  let t ← arrow (← take [.word "super",.dot,.word "horse",plusEq,.lp] t)
  let (tail,t) ← textToken (← take [.comma] (← deletes "horse" (← take [.lp] t)))
  guard (s.length + tail.length < 2^53)
  let t ← endLine [.rp,.rp,.lp,.rp] t
  let (seen,t) ← SmSuperSelect.boolean (← take [.word "getterCalled",.comma] (← same t))
  let (claim,t) ← textToken (← take [.word "this",.dot,.word "horse",.comma] (← same (← endCheck t)))
  pure (s,bad,tail,seen,claim,← take [.rc,.rc] (← endCheck t))

def functionHead (name : String) := take [.word "function",.word name,.lp,.rp,.lc]

def actions (t : Tokens) : Option (Nat × Tokens) := do
  let t ← setNull "derived" (← functionHead "ruin" t)
  let (n,t) ← number (← tight (← take [.word "return"] t))
  let t ← functionHead "reset" (← take [.rc] (← finish t))
  let t ← endLine [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "derived",.dot,
    .word "prototype",.comma,.word "base",.dot,.word "prototype",.rp] t
  let t ← newCall "derived" (← take [.rc,.word "let",.word "instance",.eq] t)
  pure (n,t)

def invoke (field : String) := endLine [.word "instance",.dot,.word field,.lp,.rp]
def reset := endLine [.word "reset",.lp,.rp]
def count (field : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "instance",.dot,.word field,.comma] (← same t))
  pure (n,← endCheck t)

def parse (ts : Tokens) : Option Program := do
  let (z,t) ← assignment (← defs ts)
  let (pig,t) ← simple t
  let (s,bad,tail,seen,claim,t) ← inner t
  let (n,t) ← actions t
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t)
  let t ← endLine [.word "instance",.dot,.word "testElem",.lp,.rp,.rp] t
  let (a,t) ← count "methodCalled" (← invoke "testProp" (← reset t))
  let (b,t) ← count "methodCalled" (← invoke "testPropCallDeleted" (← reset t))
  let (c,t) ← count "prop" (← invoke "testElemAssign" t)
  let t ← invoke "testAssignElemPropValChange" (← reset t)
  let [] ← invoke "testCompoundAssignProp" (← invoke "testAssignProp" t) | none
  pure ⟨n,a,b,c,z,pig,s,bad,tail,seen,claim⟩

end JsProof.Test262.SmSuperSequence
