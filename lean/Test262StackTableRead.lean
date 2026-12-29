import Test262StackTablePrototype
import Test262StackDataRead

/-!
Consume both loops, including the exact constructor identity test, row indices, concatenations, result assertions and cleanup. Reject a missing final control or a changed helper call mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackTable
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

open StackData (Spec One Parents Round trip)
open ErrorIdentity (kinds)
open StackNative (Born born Args atPrototype)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open StackAccess (same accessorHead)
open StackNative (tableHead again)
open StackProbe (loop has stk)
open StackData (valueHead descriptor)
abbrev lex := StackAccess.lex

def label (name : String) (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← take [.comma,.word name,.plus] ts)
  take [.rp,.semi] t

def receiver (obj name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (v,r) ← string (← take (StackGuard.call obj) ts)
  return (v,← take [.plus,.word name,.rp,.semi] r)

def verifiedSpec (obj name : String) (ts : Tokens) : Option (Spec × Tokens) := do
  let (v,r) ← string (← take (.word "verifyProperty"::valueHead obj) ts)
  descriptor v (← take [.plus,.word name] r)

def absent (ts : Tokens) : Option Tokens := do
  let r ← same [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "proto",.comma,stk,.rp] ts
  label "label" (← take [.word "undefined"] r)

def prototypeRead (ts : Tokens) : Option Program := do
  let t ← take ([.word "var",.word "prototypes",.eq,.lb,.rb,.semi] ++
    loop "Ctor" "allErrorConstructors" ++ [.word "if",.lp,.word "Ctor",.same,.word "Error",.rp,
    .word "continue",.semi,.word "prototypes",.dot,.word "push",.lp,.lb,.word "Ctor",.dot,.word "name",
    .plus,.str (ascii ".prototype"),.comma,.word "Ctor",.dot,.word "prototype"] ++ again "prototypes" ++
    StackNative.index "prototypes" "label" 0 ++ StackNative.index "prototypes" "proto" 1) ts
  let (v,a) ← receiver "proto" "label" (← absent t)
  let (d,b) ← verifiedSpec "proto" "label" a
  StackNative.last (← absent b)
  return .prototypes ⟨v,d⟩

def instanceRead (ts : Tokens) : Option Program := do
  let t ← take (tableHead "errors" ++ [
    .comma,.word "makeNativeError",.lp,.word "Ctor",.comma,.word "true",.rp] ++ again "errors" ++
    StackNative.index "errors" "name" 0 ++ StackNative.index "errors" "err" 1) ts
  let (b,u) ← boolean (← same (has "hasOwnProperty" [.word "err"]) t)
  let (v,r) ← receiver "err" "name" (← take [.word "var",.word "result",.eq] (← label "name" u))
  let k ← label "name" (← take [.word "undefined"] (← same [.word "result"] r))
  let (d,x) ← verifiedSpec "err" "name" k
  let (tail,[]) ← StackData.begin "plain" [.lc,.rc] (← take [.rc] x) | none
  return .instances b ⟨v,d⟩ tail

def parse (ts : Tokens) : Option Program := do
  let t ← accessorHead .set ts
  prototypeRead t <|> instanceRead t

end JsProof.Test262.StackTable
