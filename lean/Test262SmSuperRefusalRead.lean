import Test262SmSuperAbsentCatch
import ObjectSuperStore

/-!
Read both inherited non-writable and conflicting own property cases. Keep all initial, attempted and observed values. The empty setter is deliberate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRefusal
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
abbrev lex := SmSuperSpread.lex

structure Values3 where
  first : Nat
  second : Nat
  fourth : Nat
  deriving Lean.ToExpr

structure Trial where
  initial : Values3
  data : Nat
  getter : Nat
  setter : Nat
  pair : Nat
  expected : Values3
  deriving Lean.ToExpr

inductive Program where
  | own (name : String) (p : Trial)
  | inherited (name : String) (inClass inObject : Nat)
  deriving Lean.ToExpr

def define (ts : Tokens) (object : List Lexeme) (field : String) : Option Tokens := do
  take ([Lexeme.word "Object",.dot,.word "defineProperty",.lp] ++ object ++
    [Lexeme.comma,.str (ascii field),.comma,.lc]) ts
def slot (ts : Tokens) (field : String) := do
  take [.word "configurable",.colon,.word "true",.comma] (← define ts [.word "this"] field)
def defined (ts : Tokens) := do finish (← take [.rc,.rp] ts)
def getter (t : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
  let (n,t) ← number (← tight t)
  pure (n,← take [.rc] (← finish t))
def setter (t : Tokens) := do
  let (_,t) ← cls (← take [.word "set",.colon,.word "function",.lp] t)
  take [.rp,.lc,.rc] t

def definitions (ts : Tokens) : Option (Values3 × Tokens) := do
  let (v,t) ← number (← take [.word "writable",.colon,.word "false",.comma,.word "value",.colon]
    (← slot ts "prop1"))
  let (g,t) ← getter (← slot (← defined t) "prop2")
  let t ← setter (← slot (← defined t) "prop3")
  let (h,t) ← getter (← slot (← defined t) "prop4")
  pure (⟨v,g,h⟩,← take [.rc] (← defined (← setter (← take [.comma] t))))

def assign (ts : Tokens) (field : String) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "super",.dot,.word field,.eq] ts)
  pure (n,← take [.rc] (← finish t))
def attempt (ts : Tokens) (method field : String) := do
  assign (← take [.word method,.lp,.rp,.lc] ts) field
def typeFailure (expr : List Lexeme) (t : Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t
  finish (← take ([Lexeme.arrow] ++ expr ++ [Lexeme.rp]) (← tight t))

def check (t : Tokens) (f k : String) := do
  let t ← typeFailure [.word "x",.dot,.word f,.lp,.rp] t
  take [.word "x",.dot,.word k,.comma] (← SmSuperDelete.same t)
def checkNumber (ts : Tokens) (f k : String) : Option (Nat × Tokens) := do
  let (n,t) ← number (← check ts f k)
  pure (n,← SmSuperDelete.endCheck t)

def own (ts : Tokens) : Option Program := do
  let (name,t) ← cls ts
  guard (name != "x")
  let (values,t) ← definitions (← SmSuperDelete.ctor (← take [.lc] t))
  let (one,t) ← attempt t "f1" "prop1"
  let (two,t) ← attempt t "f2" "prop2"
  let (three,t) ← attempt t "f3" "prop3"
  let (four,t) ← attempt t "f4" "prop4"
  let t ← SmSuperDelete.newCall name (← take [.rc,.word "var",.word "x",.eq] t)
  let (i,t) ← checkNumber t "f1" "prop1"
  let (j,t) ← checkNumber t "f2" "prop2"
  let t ← SmSuperDelete.endCheck (← take [.word "undefined"] (← check t "f3" "prop3"))
  let (k,[]) ← checkNumber t "f4" "prop4" | none
  pure (.own name ⟨values,one,two,three,four,⟨i,j,k⟩⟩)

def inherited (ts : Tokens) : Option Program := do
  let t ← define ts [.word "Object",.dot,.word "prototype"] "prop"
  let t ← defined (← take [.word "writable",.colon,.word "false"] t)
  let (name,t) ← cls (← take [.word "class"] t)
  let (i,t) ← assign (← SmSuperDelete.ctor (← take [.lc] t)) "prop"
  let t ← typeFailure [.word "new",.word name,.lp,.rp] (← take [.rc] t)
  let (j,t) ← attempt (← take [.lp,.lc] t) "test" "prop"
  let t ← finish (← take [.rc,.rp,.dot,.word "test",.lp,.rp] t)
  let [] ← SmSuperDelete.endCheck (← take [.word "Object",.dot,.word "prototype",.dot,.word "prop",
    .comma,.word "undefined"] (← SmSuperDelete.same t)) | none
  pure (.inherited name i j)

def parse : Tokens → Option Program
  | ⟨.word "class",_⟩::t => own t
  | t => inherited t

end JsProof.Test262.SmSuperRefusal
