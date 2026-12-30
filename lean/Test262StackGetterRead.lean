import Test262StackGetterProxy
import Test262StackGetterPlain
import Test262StackProbeRead

/-!
The only regexp literal accepted is the unflagged /re/ at the fifth receiver position. All constructors, guarded feature tests and empty Promise executor are checked. The get trap forwards its original receiver with no line terminator after return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGetter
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
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open StackAccess (same proto descriptor bind accessorHead feature row)
open StackProbe (stk)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← match c,cs with
      | '/','r'::'e'::'/'::t => some (Runtime.Lex.Part.symbol (.word "/re/!"),t)
      | _,_ => StackAccess.read line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match scan (input.length+1) false input with
  | none => reject "stack-get" "unsupported token"
  | some ts => .ok ts

inductive Mode where
  | foreign | plain | proxy
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | foreign (b a first other second : Text)
  | plain (own : Text)
  | proxy (one two : Text) (count : Nat)
  deriving Repr, Lean.ToExpr

def stringCheck (expr : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← same expr ts)
  return (s,← message t)

def expectUndefined (expr : List Lexeme) (ts : Tokens) : Option Tokens := do
  message (← take [.word "undefined"] (← same expr ts))

def different (a b : List Lexeme) (ts : Tokens) : Option Tokens := do
  message (← take ([.word "assert",.dot,.word "notSameValue",.lp] ++ a ++ [.comma] ++ b) ts)

def protoB := [Lexeme.word "realmB",.dot] ++ proto
def callHead (getter : String) : List Lexeme := [.word getter,.dot,.word "call",.lp]
def callGet (getter : String) (expr : List Lexeme) := callHead getter ++ expr ++ [.rp]

def realmHead (r : Role) (ts : Tokens) : Option Tokens := do
  let t ← StackAccess.bind r (r.word ++ "A") ts
  let u ← take [.word "var",.word "realmB",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi] t
  different proto protoB u

def errB (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.word "var",.word "errB",.eq,.word "new",.word "realmB",
    .dot,.word "Error",.lp] ts)
  return (s,← take [.rp,.semi] t)

def newPlain := [Lexeme.word "var",.word "plainB",.eq,.word "new",.word "realmB",
    .dot,.word "Object",.lp,.rp,.semi]

def otherAccessor (r : Role) (ts : Tokens) : Option (Text × Tokens) := do
  let localName := r.word ++ "A"
  let otherName := r.word ++ "B"
  let t ← take ([.word "var",.word otherName,.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp] ++ protoB ++ [.comma,stk,.rp,.dot,.word r.word,.semi]) ts
  let (f,u) ← stringCheck [.word "typeof",.word otherName] t
  return (f,← different [.word localName] [.word otherName] u)

def foreignRead (ts : Tokens) : Option Program := do
  let (b,w) ← errB (← realmHead .get ts)
  let (first,x) ← stringCheck (.word "typeof"::callGet "getA" [.word "errB"]) w
  let y ← expectUndefined (callGet "getA" [.word "plainB"]) (← take newPlain x)
  let z ← expectUndefined (callGet "getA" protoB) y
  let (f,v) ← otherAccessor .get z
  let (a,j) ← string (← take [.word "var",.word "errA",.eq,.word "new",.word "Error",.lp] v)
  let (second,[]) ← stringCheck (.word "typeof"::callGet "getB" [.word "errA"]) (← take [.rp,.semi] j) | none
  return .foreign b a first f second

def body : List Lexeme := [.word "function",.lp,.rp,.lc,.rc]

def makeTokens (name : String) (args : List Lexeme := []) : List Lexeme :=
  [.word "new",.word name,.lp] ++ args ++ [.rp]

def featureRow (name : String) (args : List Lexeme) (ts : Tokens) :=
  do row (makeTokens name args) (← take ([Lexeme.comma] ++ feature name) ts)

def nextRow (expr : List Lexeme) (ts : Tokens) := do row expr (← take [.comma] ts)

def inputs (ts : Tokens) : Option Tokens := do
  let t ← accessorHead .get ts
  let a ← row [.lc,.rc] (← take [.word "var",.word "receivers",.eq,.lb] t)
  let b ← nextRow [.lc,.word "__proto__",.colon,.word "null",.rc] a
  let c ← nextRow [.lb,.rb] b
  let d ← nextRow body c
  let e ← nextRow [.word "/re/!"] d
  let f ← nextRow (makeTokens "Date") e
  let g ← nextRow (makeTokens "Boolean" [.word "true"]) f
  let h ← nextRow (makeTokens "Number" [.number 0]) g
  let i ← nextRow (makeTokens "String" [.str []]) h
  let j ← featureRow "ArrayBuffer" [.number 0] i
  let k ← featureRow "Map" [] j
  let l ← featureRow "Set" [] k
  let v ← featureRow "WeakMap" [] l
  let m ← featureRow "WeakSet" [] v
  let p ← featureRow "Promise" body m
  let q ← featureRow "Int8Array" [] p
  take [.rb,.semi] q

def takeItem (name : String) (i : Nat) : List Lexeme :=
  [.word "var",.word name,.eq,.word "receivers",.lb,.word "i",.rb,.lb,.number i,.rb,.semi]

def visit : List Lexeme :=
  [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<",
   .word "receivers",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc,.word "if",.lp,
   .bang,.word "receivers",.lb,.word "i",.rb,.rp,.word "continue",.semi] ++
  takeItem "label" 0 ++ takeItem "value" 1

def created (name : String) :=
  [Lexeme.word "var",.word name,.eq,.word "Object",.dot,.word "create",.lp] ++ proto ++ [.rp,.semi]

def plainRead (ts : Tokens) : Option Program := do
  let t ← same (callGet "get" [.word "value"]) (← take visit (← inputs ts))
  let a ← take ([.word "undefined",.comma,.word "label",.rp,.semi,.rc] ++ created "fakeError") t
  let b ← expectUndefined (callGet "get" [.word "fakeError"]) a
  let (v,c) ← string (← take (created "fakeErrorWithStack" ++ [.word "Object",.dot,.word "defineProperty",
    .lp,.word "fakeErrorWithStack",.comma,stk,.comma,.lc,.word "value",.colon]) b)
  let z ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "enumerable",.colon,
    .word "true",.comma,.word "configurable",.colon,.word "true",.rc,.rp,.semi] c
  let [] ← expectUndefined (callGet "get" [.word "fakeErrorWithStack"]) z | none
  return .plain v

def newProxy : List Lexeme := [.word "new",.word "Proxy",.lp]
def guards : List Lexeme := [.comma,.word "allowProxyTraps",.lp]
def noTrap (ts : Tokens) : Option Tokens := do
  let (_,t) ← string (← take (guards ++ [.word "null",.comma]) ts)
  message (← take [.rp,.rp,.rp,.comma,.word "undefined"] t)

def proxyError (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take (newProxy ++ [.word "new",.word "Error",.lp]) ts)
  return (s,← take [.rp] t)

def trap (ts : Tokens) : Option Tokens := do
  let ⟨.word "Reflect",false⟩::tail ← take (guards ++ [.lc,.word "get",.colon,.word "function",
    .lp,.word "t",.comma,.word "key",.comma,.word "receiver",.rp,.lc,.word "if",.lp,
    .word "key",.same,stk,.rp,.lc,.word "stackTrapCalls",.addEq,.number 1,.semi,
    .rc,.word "return"]) ts | none
  let (_,u) ← string (← take [.dot,.word "get",.lp,.word "t",.comma,.word "key",.comma,
    .word "receiver",.rp,.semi,.rc,.rc,.comma] tail)
  take [.rp,.rp,.semi] u

def beginProxy := [Lexeme.word "assert",.dot,.word "sameValue",.lp] ++ callHead "get"

def proxyRead (ts : Tokens) : Option Program := do
  let (s,t) ← proxyError (← take beginProxy (← accessorHead .get ts))
  let (v,u) ← proxyError (← take [.word "var",.word "stackTrapCalls",.eq,.number 0,.semi,
    .word "var",.word "pB",.eq] (← noTrap t))
  let w ← expectUndefined [.word "pB",.dot,.word "stack"] (← trap u)
  let (n,x) ← numberLit (← same [.word "stackTrapCalls"] w)
  let [] ← noTrap (← take (beginProxy ++ newProxy ++ [.lc,.rc]) (← message x)) | none
  return .proxy s v n

def parse (ts : Tokens) : Option Program := foreignRead ts <|> plainRead ts <|> proxyRead ts

end JsProof.Test262.StackGetter
