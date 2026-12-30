import Test262DerivedThisAccess
import Test262AsyncFromSyncSyntax

/-!
Read the three complete closed Script patterns, preserving each assertion and expected constructor. The class bodies are strict independently of empty statements before the string literal. The only ASI position precedes a closing brace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedThis
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken)
abbrev lex := AsyncFromSync.lexAll

structure Trial where
  isReference : Bool
  fCalls : Nat
  bases : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | field (inside before : Bool) (observations : List Bool)
  | order (bases : Nat) (trials : List Trial)
  | access (errors : List Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
def assertThrows := take [.word "assert",.dot,.word "throws",.lp]
def same := take [.word "assert",.dot,.word "sameValue",.lp]
def referror : Reader Bool
  | ⟨.word "ReferenceError",_⟩::t => some (true,t)
  | ⟨.word "TypeError",_⟩::t => some (false,t)
  | _ => none

def ctor := take [.word "constructor",.lp,.rp,.lc]
def base := take [.word "class",.word "Base",.lc]

def superArgs (items : List Lexeme) (t : Tokens) : Option Tokens := do
  take [.rp,.semi] (← take items (← take [.word "super",.lp] t))

def construct (name : String) := take [.word "new",.word name,.lp,.rp,.semi]

def probe : Reader Bool := fun ts => do
  let (ref,t) ← referror (← assertThrows ts)
  pure (ref,← take [.comma,.word "probeCtorThis",.rp,.semi] t)

def endpoint (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word value,_⟩::t ← take [.word name,.comma] (← same ts) | none
  guard (value = "instance" ∨ value = "C")
  pure (decide (value = "instance"),← take [.rp,.semi] t)

def fieldProgram (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "probeCtorThis",.semi,.word "var",.word "thisDuringField",.semi,
    .word "var",.word "thisFromProbe",.semi,.word "var",.word "thisDuringCtor",.semi] t
  let (inside,t) ← probe (← ctor (← base t))
  let t ← take [.rc,.rc,.word "var",.word "C",.eq,.word "class",.word "extends",.word "Base",.lc,
    .word "field",.eq,.lp,.word "thisDuringField",.eq,.word "this",.comma,
    .word "thisFromProbe",.eq,.word "probeCtorThis",.lp,.rp,.rp,.semi] t
  let t ← tight (← take [.word "probeCtorThis",.eq,.lp,.rp] (← ctor t))
  let (before,t) ← probe (← take [.arrow,.word "this",.semi] t)
  let t ← take [.word "thisDuringCtor",.eq,.word "this",.semi,.rc,.rc,.semi,
    .word "var",.word "instance",.eq] (← superArgs [] t)
  let (a,t) ← endpoint "thisDuringField" (← construct "C" t)
  let (b,t) ← endpoint "thisFromProbe" t
  let (c,[]) ← endpoint "thisDuringCtor" t | none
  pure (.field inside before [a,b,c])

def message (t : Tokens) := do
  let (_,t) ← textToken (← take [.comma] t)
  take [.rp,.semi] t

def count (name : String) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken (← take [.word name,.comma] (← same t))
  pure (n,← message t)

def caught (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "exn",.eq,.word "e",.semi,.rc] t
  let (ref,t) ← referror (← take [.word "exn",.word "instanceof"] (← same t))
  pure (ref,← message (← take [.comma,.word "true"] t))

def zero (name : String) := take [.word name,.eq,.number 0,.semi]

def trial (args : List Lexeme) (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take [.word "exn",.eq,.word "null",.semi] ts
  let t ← take [.word "try",.lc] (← zero "fCalled" (← zero "baseCalled" t))
  let (ref,t) ← caught (← superArgs args t)
  let (f,t) ← count "fCalled" t
  let (b,t) ← count "baseCalled" t
  let t ← message (← take [.word "this",.comma,.word "obj"] (← same t))
  pure (⟨ref,f,b⟩,t)

def bump (name : String) (t : Tokens) := do
  take [.increment] (← tight (← take [.word name] t))

def orderProgram (ts : Tokens) : Option Program := do
  let t ← ctor (← base (← zero "baseCalled" (← take [.word "var"] ts)))
  let t ← AsyncFromSync.finish (← bump "baseCalled" t)
  let t ← zero "fCalled" (← take [.rc,.rc,.word "var"] t)
  let t ← bump "fCalled" (← take [.word "function",.word "f",.lp,.rp,.lc] t)
  let t ← tight (← take [.semi,.word "return"] t)
  let t ← ctor (← take [.number 3,.semi,.rc,.word "class",.word "Subclass1",.word "extends",.word "Base",.lc] t)
  let (base,t) ← count "baseCalled" (← superArgs [] (← zero "baseCalled" t))
  let t ← take [.word "var",.word "obj",.eq,.word "this",.semi,.word "var"] t
  let marker : List Lexeme := [.word "f",.lp,.rp]
  let nested : List Lexeme := [.word "super",.lp,.rp]
  let (a,t) ← trial marker t
  let (b,t) ← trial (nested ++ [.comma] ++ marker) t
  let (c,t) ← trial (marker ++ [.comma] ++ nested) t
  let [] ← construct "Subclass1" (← take [.rc,.rc] t) | none
  pure (.order base [a,b,c])

def localScope (t : Tokens) : Option Tokens := do
  ctor (← take [.word "function",.lp,.rp,.lc,.word "class",.word "C",.word "extends",.word "Base",.lc] t)

def callLocal (t : Tokens) : Option Tokens := do
  take [.rc,.rc,.semi,.word "new",.word "C",.lp,.rp,.semi,.rc] t

def iife (t : Tokens) : Option Tokens := do localScope (← take [.lp] t)
def endIife (t : Tokens) : Option Tokens := do take [.lp,.rp,.rp,.semi] (← callLocal t)

def early (args : List Lexeme) (method : Bool) (t : Tokens) : Option (Bool × Tokens) := do
  let (ref,t) ← referror (← assertThrows t)
  let t ← localScope (← take [.comma] t)
  let t ← take (if method then [.word "super",.dot,.word "method",.lp,.rp,.semi] else []) t
  pure (ref,← take [.rp,.semi] (← callLocal (← superArgs args t)))

def semis : Nat → Tokens → Option Tokens
  | 0,_ => none
  | n+1,⟨.semi,_⟩::t => semis n t
  | _+1,t => some t

def objectClass (x : String) (t : Tokens) : Option Tokens := do
  let t ← ctor (← take [.word "class",.word x,.word "extends",.word "Object",.lc] t)
  let t ← take [.str (GeneratorMeta.ascii "use strict"),.semi] (← semis 10 t)
  let t ← superArgs [] (← semis 10 t)
  construct x (← take [.rc,.rc,.semi] t)

def accessProgram (ts : Tokens) : Option Program := do
  let t ← iife (← take [.rc] (← base ts))
  let t ← endIife (← superArgs [] (← take [.word "var",.word "y",.semi] t))
  let (a,t) ← early [.word "this",.dot,.word "x"] false t
  let (b,t) ← early [.word "this"] false t
  let (c,t) ← early [.word "this"] true t
  let (d,t) ← early [.word "super",.dot,.word "method",.lp,.rp] false t
  let (e,t) ← early [.word "super",.lp,.rp] false t
  let nums : List Lexeme := [.number 1,.comma,.number 2]
  let (f,t) ← early (nums ++ [.comma,.word "Object",.dot,.word "getPrototypeOf",.lp,.word "this",.rp]) false t
  let t ← superArgs nums (← take [.lc] (← iife t))
  let t ← endIife (← take [.rc] t)
  let t ← endIife (← superArgs [] (← take [.word "if",.lp,.number 1,.rp] (← iife t)))
  let [] ← objectClass "C3" (← objectClass "C2" (← objectClass "C1" t)) | none
  pure (.access [a,b,c,d,e,f])

end Read

def parse (t : Tokens) : Option Program :=
  Read.fieldProgram t <|> Read.orderProgram t <|> Read.accessProgram t

end JsProof.Test262.DerivedThis
