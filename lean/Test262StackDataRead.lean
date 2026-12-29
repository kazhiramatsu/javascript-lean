import Test262StackDataNative
import Test262StackGuardRead

/-!
Read an exact four-field descriptor at every defineProperty and verifyProperty site. Preserve computed expectations separately from setter arguments. Null-prototype and object-literal receivers have different parse trees.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackData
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
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open StackAccess (same accessorHead throws caught callHead)
open StackNative (newError last)
open StackProbe (loop endLabel stk)
open StackGuard (throwsCall call)
abbrev lex := StackAccess.lex

def descriptor (value : Text) (ts : Tokens) : Option (Spec × Tokens) := do
  let (w,t) ← boolean (← take [.comma,.word "writable",.colon] ts)
  let (e,u) ← boolean (← take [.comma,.word "enumerable",.colon] t)
  let (c,v) ← boolean (← take [.comma,.word "configurable",.colon] u)
  return (⟨value,w,e,c⟩,← take [.comma,.rc,.rp,.semi] v)

def valueHead (name : String) : List Lexeme :=
  [.lp,.word name,.comma,stk,.comma,.lc,.word "value",.colon]

def readSpec (head : List Lexeme) (name : String) (ts : Tokens) : Option (Spec × Tokens) := do
  let (v,t) ← string (← take (head ++ valueHead name) ts)
  descriptor v t

def verify := readSpec [.word "verifyProperty"]
def define := readSpec [.word "Object",.dot,.word "defineProperty"]

def sent (name : String) (ts : Tokens) (setter := "set") : Option (Text × Tokens) := do
  let (v,t) ← string (← take [.word setter,.dot,.word "call",.lp,.word name,.comma] ts)
  return (v,← take [.rp,.semi] t)

def oneArg (name : String) (ts : Tokens) (setter := "set") : Option (One × Tokens) := do
  let (v,t) ← sent name ts setter
  let (d,u) ← verify name t
  return (⟨v,d⟩,u)

def begin (name : String) (val : List Lexeme) (ts : Tokens) : Option (One × Tokens) := do
  oneArg name (← take ([.word "var",.word name,.eq] ++ val ++ [.semi]) ts)

def other (ts : Tokens) : Option Program := do
  let (a,t) ← begin "plain" [.lc,.rc] ts
  let (b,u) ← begin "arr" [.lb,.rb] t
  let (c,v) ← begin "fn" [.word "function",.lp,.rp,.lc,.rc] u
  let (d,[]) ← begin "fakeError" ([.word "Object",.dot,.word "create",.lp] ++ StackAccess.proto ++ [.rp]) v | none
  return .other [(.plain,a),(.array,b),(.fn,c),(.fake,d)]

def bare (ts : Tokens) : Option Program := do
  let (op,[]) ← begin "nullProto" [.lc,.word "__proto__",.colon,.word "null",.rc] ts | none
  return .other [(.bare,op)]

def rejected (name : String) (lock : Bool) (ts : Tokens) : Option (Change × Tokens) := do
  let (s,r) ← newError name "Ctor" ts
  let (d,k) ← define name r
  let t ← if lock then take [.word "Object",.dot,.word "preventExtensions",.lp,.word name,.rp,.semi] k
    else pure k
  let (v,u) ← throwsCall name t
  let (e,z) ← verify name (← endLabel u)
  return (⟨s,d,v,e⟩,z)

def failed (ts : Tokens) : Option Program := do
  let (a,t) ← rejected "err" false ts
  let (b,u) ← rejected "frozen" true t
  last u
  return .native (.blocked a b)

def changed (ts : Tokens) : Option Program := do
  let (s,r) ← newError "err" "Ctor" ts
  let (d,k) ← define "err" r
  let (op,z) ← oneArg "err" k
  last z
  return .native (.update ⟨s,d,op.value,op.expected⟩)

def fresh (ts : Tokens) : Option Program := do
  let (s,r) ← newError "err" "Ctor" ts
  let (v,k) ← sent "err" r
  let (seen,t) ← string (← same [.word "err",.dot,.word "stack"] k)
  let (d,end_) ← verify "err" (← endLabel t)
  last end_
  return .native (.create s seen ⟨v,d⟩)

def parse (ts : Tokens) : Option Program := do
  let t ← accessorHead .set ts
  match take (loop "Ctor") t with
  | some u => fresh u <|> changed u <|> failed u
  | none => other t <|> bare t

end JsProof.Test262.StackData
