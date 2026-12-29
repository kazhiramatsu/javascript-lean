import Test262StackProbeObserve
import Test262StackAccessRead

/-!
Both loops require all seven constructors via the authenticated nativeErrors helper. Assertion labels permit arbitrary strings and no code. Accessor metadata includes both explicit names and lengths and requires the actual stack key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProbe
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open StackAccess (same proto descriptor)
abbrev lex := StackAccess.lex

def loop (name : String) (collection := "nativeErrors") : List Lexeme :=
  [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<",
   .word collection,.dot,.word "length",.semi,.increment,.word "i",.rp,.lc,
   .word "var",.word name,.eq,.word collection,.lb,.word "i",.rb,.semi]

def stk := Lexeme.str (ascii "stack")

def endLabel (ts : Tokens) (name := "Ctor") : Option Tokens := do
  let (_,t) ← string (← take [.comma,.word name,.dot,.word "name",.plus] ts)
  take [.rp,.semi] t

def has (name : String) (obj : List Lexeme) : List Lexeme :=
  [.word "Object",.dot,.word "prototype",.dot,.word name,.dot,.word "call",.lp] ++
    obj ++ [.comma,stk,.rp]

def expected (q : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← boolean (← same q ts)
  return (b,← endLabel t)

def missing (q : List Lexeme) (ts : Tokens) : Option Tokens := do
  endLabel (← take [.word "undefined"] (← same ([.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp] ++ q ++ [.comma,stk,.rp]) ts))

def tag (r : Role) (ts : Tokens) : Option (Text × Tokens) := do
  let (g,t) ← string (← same [.word "typeof",.word "desc",.dot,.word r.word] ts)
  return (g,← endLabel t)

def ownRead (s : Text) (ts : Tokens) : Option Program := do
  let (b,t) ← expected (has "hasOwnProperty" [.word "err"]) ts
  let x ← missing [.word "err"] t
  let y ← take [.word "if",.lp,.word "Ctor",.word "!==",.word "Error",.rp,.lc] x
  let z ← missing [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "err",.rp] y
  let w ← endLabel (← take ([.rc,.word "var",.word "desc",.eq] ++ descriptor ++ [.semi,
    .word "assert",.dot,.word "notSameValue",.lp,.word "desc",.comma,.word "undefined"]) z)
  let (g,r) ← tag .get w
  let (p,h) ← tag .set r
  let [.mk .rc _] ← pure h | none
  return .own s b g p

def negative (field : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let first ← same [.word "Object",.dot,.word field,.lp,.word "err",.rp,
    .dot,.word "indexOf",.lp,stk,.rp] ts
  let (n,t) ← numberLit (← take [.minus] first)
  return (n,← endLabel t)

def enumRead (s : Text) (ts : Tokens) : Option Program := do
  let (ks,a) ← negative "keys" ts
  let (ns,b) ← negative "getOwnPropertyNames" a
  let t ← take [.word "var",.word "sawStack",.eq,.word "false",.semi,.word "for",.lp,
    .word "var",.word "key",.word "in",.word "err",.rp,.lc,.word "if",.lp,.word "key",.same,
    stk,.rp,.lc,.word "sawStack",.eq,.word "true",.semi,.rc,.rc] b
  let (saw,v) ← expected [.word "sawStack"] t
  let (self,w) ← expected (has "propertyIsEnumerable" [.word "err"]) v
  let (parent,x) ← expected (has "propertyIsEnumerable" proto) w
  let (j,y) ← string (← same [.word "JSON",.dot,.word "stringify",.lp,.word "err",.rp] x)
  let z ← take [.word "var",.word "copy",.eq,.word "Object",.dot,.word "assign",.lp,.lc,
    .rc,.comma,.word "err",.rp,.semi] (← endLabel y)
  let (copy,[.mk .rc _]) ← expected (has "hasOwnProperty" [.word "copy"]) z | none
  return .names s ks ns saw self parent j copy

def nativeRead (ts : Tokens) : Option Program := do
  let t ← take (loop "Ctor" ++ [.word "var",.word "err",.eq,.word "new",.word "Ctor",.lp]) ts
  let (s,x) ← string t
  let u ← take [.rp,.semi] x
  ownRead s u <|> enumRead s u

def signature (r : Role) (ts : Tokens) : Option (Text × Nat × Tokens) := do
  let (name,t) ← string (← take [.word r.word,.colon,.lc,.word "name",.colon] ts)
  let (n,x) ← numberLit (← take [.comma,.word "length",.colon] t)
  return (name,n,← take [.rc,.comma] x)

def property (ts : Tokens) : Option Program := do
  let t ← take ([.word "verifyPrimordialAccessorProperty",.lp] ++ proto ++ [.comma,stk,.comma,.lc]) ts
  let (g,n,u) ← signature .get t
  let (s,m,v) ← signature .set u
  let (_,w) ← string (← take [.rc,.comma,.lc,.word "label",.colon] v)
  let [] ← take [.rc,.rp,.semi] w | none
  return .property g n s m

def parse (ts : Tokens) : Option Program := nativeRead ts <|> property ts

end JsProof.Test262.StackProbe
