import Test262StackNativeRun
import Test262StackProbeRead

/-!
The error table distinguishes constructor and function calls. The second loop refers to the captured rows. Both loops require exact source indices, statement order and the selected helper names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackNative
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open StackAccess (same proto descriptor accessorHead)
open StackProbe (endLabel stk)
abbrev lex := StackAccess.lex

def direct (name : String) : List Lexeme :=
  [.word "get",.dot,.word "call",.lp,.word name,.rp]

def member (name : String) : List Lexeme := [.word name,.dot,.word "stack"]

def stringCheck (expr : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let (g,t) ← string (← same expr ts)
  return (g,← endLabel t)

def tagCheck (name : String) (ts : Tokens) : Option (Text × Tokens) :=
  stringCheck (.word "typeof"::direct name) ts

def missing (expr : List Lexeme) (ts : Tokens) : Option Tokens := do
  endLabel (← take [.word "undefined"] (← same expr ts))

def newError (name ctor : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.word "var",.word name,.eq,.word "new",.word ctor,.lp] ts)
  return (s,← take [.rp,.semi] t)

def last (t : Tokens) : Option Unit := do
  let [] ← take [.rc] t | none

def shadow (ts : Tokens) : Option Program := do
  let (s,t) ← newError "err" "Ctor" ts
  let (v,u) ← string (← take [.word "Object",.dot,.word "defineProperty",.lp,.word "err",
    .comma,stk,.comma,.lc,.word "value",.colon] t)
  let z ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "enumerable",.colon,
    .word "true",.comma,.word "configurable",.colon,.word "true",.comma,.rc,.rp,.semi] u
  let (expect,q) ← stringCheck (member "err") z
  let (tag,b) ← tagCheck "err" q
  last b
  return .shadow s v expect tag

def inheritRead (ts : Tokens) : Option Program := do
  let (s,t) ← newError "protoErr" "Ctor" ts
  let v ← take [.word "var",.word "o",.eq,.lc,.word "__proto__",.colon,.word "protoErr",.rc,.semi] t
  let x ← missing (direct "o") v
  let y ← missing (member "o") x
  let (tag,z) ← tagCheck "protoErr" y
  last z
  return .native (.proto s) tag

def subRead (ts : Tokens) : Option Program := do
  let start ← take [.word "var",.word "Sub",.eq,.word "class",.word "extends",.word "Ctor",
    .lc,.rc,.semi] ts
  let (s,t) ← newError "e" "Sub" start
  let (a,v) ← tagCheck "e" t
  let (b,w) ← stringCheck (.word "typeof"::member "e") v
  last w
  return .inherited s a b

def ordinary (ts : Tokens) : Option Program := do
  let t ← take (StackProbe.loop "Ctor") ts
  shadow t <|> inheritRead t <|> subRead t

def reflectedRead (ts : Tokens) : Option Program := do
  let t ← take ([.word "function",.word "NotAnError",.lp,.rp,.lc,.rc] ++ StackProbe.loop "Ctor" ++
    [.word "var",.word "e",.eq,.word "Reflect",.dot,.word "construct",.lp,.word "Ctor",
    .comma,.lb]) ts
  let (s,u) ← string t
  let p ← take [.rb,.comma,.word "NotAnError",.rp,.semi] u
  let x ← same [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "e",.rp] p
  let y ← endLabel (← take [.word "NotAnError",.dot,.word "prototype"] x)
  let (tag,z) ← tagCheck "e" y
  last (← missing (member "e") z)
  return .native (.other s) tag

def tableHead (table : String) :=
  [Lexeme.word "var",.word table,.eq,.lb,.rb,.semi] ++
    StackProbe.loop "Ctor" "allErrorConstructors" ++
    [.word table,.dot,.word "push",.lp,.lb,.word "Ctor",.dot,.word "name"]

def again (table : String) : List Lexeme :=
  [.rb,.rp,.semi,.rc,.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,
   .word "i",.word "<",.word table,.dot,.word "length",.semi,.increment,.word "i",.rp,.lc]

def index (table name : String) (i : Nat) : List Lexeme :=
  [.word "var",.word name,.eq,.word table,.lb,.word "i",.rb,.lb,.number i,.rb,.semi]

def prototypeRead (ts : Tokens) : Option Program := do
  let t ← take (tableHead "prototypes" ++ [.plus,.str (ascii ".prototype"),.comma,.word "Ctor",
    .dot,.word "prototype"] ++ again "prototypes" ++ index "prototypes" "label" 0 ++
    index "prototypes" "proto" 1) ts
  let z ← take [.word "undefined",.comma,.word "label",.rp,.semi,.rc] (← same (direct "proto") t)
  let [] ← message (← take [.word "undefined"] (← same (proto ++ [.dot,.word "stack"]) z)) | none
  return .prototypes

def rowCheck (expr : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let (g,t) ← string (← same (.word "typeof"::expr) ts)
  let (_,u) ← string (← take [.comma,.word "name",.plus] t)
  return (g,← take [.rp,.semi] u)

def instanceRead (ts : Tokens) : Option Program := do
  let t ← take (tableHead "errors" ++ [
    .comma,.word "makeNativeError",.lp,.word "Ctor",.comma,.word "true",.rp,
    .comma,.word "makeNativeError",.lp,.word "Ctor",.comma,.word "false",.rp] ++ again "errors" ++
    index "errors" "name" 0 ++ index "errors" "err" 1 ++ index "errors" "err2" 2) ts
  let (a,u) ← rowCheck (direct "err") t
  let (b,v) ← rowCheck (member "err") u
  let (c,w) ← rowCheck (direct "err2") v
  let (d,z) ← rowCheck (direct "err") w
  last z
  return .instances a b c d

def parse (ts : Tokens) : Option Program := do
  let t ← accessorHead .get ts
  ordinary t <|> reflectedRead t <|> prototypeRead t <|> instanceRead t

end JsProof.Test262.StackNative
