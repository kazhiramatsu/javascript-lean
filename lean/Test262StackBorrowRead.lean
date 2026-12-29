import Test262StackBorrowRun
import Test262StackDataRead
import Test262StackGetterRead

/-!
Keep both sides of the foreign throw test, the ordered sequence of all delete and brand checks, the three failed assignments, and the final top-level home write. No substitution of TypeError from a different realm is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackBorrow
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
open StackAccess (same accessorHead throws caught callHead proto)
open StackNative (newError last direct member tagCheck stringCheck)
open StackProbe (loop endLabel stk has expected)
open StackData (oneArg verify sent)
abbrev lex := StackAccess.lex

def thrown (ctor obj : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let (x,t) ← string (← take ([.word "assert",.dot,.word "throws",.lp] ++ ctor ++
    [.comma,.word "function",.lp,.rp,.lc] ++ StackGetter.callHead "setA" ++ obj ++ [.comma]) ts)
  return (x,← message (← take ([.rp] ++ StackAccess.caught) t))

def cross (ts : Tokens) : Option Program := do
  let (s,u) ← StackGetter.errB (← StackGetter.realmHead .set ts)
  let (before,k) ← boolean (← same (has "hasOwnProperty" [.word "errB"]) u)
  let (a,t) ← oneArg "errB" (← message k) "setA"
  let (b,i) ← oneArg "plainB" (← take StackGetter.newPlain t) "setA"
  let (tag,q) ← StackGetter.otherAccessor .set i
  let (x,r) ← thrown [.word "realmB",.dot,.word "TypeError"] StackGetter.protoB q
  let (y,[]) ← thrown [.word "TypeError"] proto r | none
  return .cross s before a b tag x y

def own := has "hasOwnProperty" [.word "err"]
def remove := Lexeme.word "delete"::member "err"

def deleteRead (ts : Tokens) : Option Program := do
  let (s,r) ← newError "err" "Ctor" (← take (loop "Ctor") (← accessorHead .set ts))
  let (a,j) ← expected remove r
  let (b,k) ← expected own j
  let (tag,l) ← tagCheck "err" k
  let (v,t) ← sent "err" l
  let (c,u) ← expected own t
  let (seen,q) ← stringCheck (member "err") u
  let (d,m) ← expected remove q
  let (e,n) ← expected own m
  let (inheritTag,z) ← stringCheck (.word "typeof" :: member "err") n
  let (directTag,last_) ← tagCheck "err" z
  last last_
  return .delete s a b tag v c seen d e inheritTag directTag

def tryValue (v : Lexeme) (ts : Tokens) : Option Tokens := do
  endLabel (← take (throws ++ member "err" ++ [.eq,v] ++ StackAccess.caught) ts)

def assigned (ts : Tokens) : Option Program := do
  let (value,r) ← string (← take ([.word "var",.word "plain",.eq,.word "Object",.dot,.word "create",
    .lp] ++ proto ++ [.rp,.semi] ++ member "plain" ++ [.eq]) ts)
  let (d,u) ← verify "plain" (← take [.semi] r)
  let (s,t) ← newError "err" "Ctor" (← take (loop "Ctor") u)
  let i ← tryValue (.word "undefined") (← tryValue (.number 0) (← tryValue (.word "null") t))
  let (tag,h) ← tagCheck "err" i
  let (v,j) ← string (← take (member "err" ++ [.eq]) h)
  let (seen,k) ← stringCheck (member "err") (← take [.semi] j)
  let (top,l) ← string (← take ([.rc] ++ throws ++ proto ++ [.dot,.word "stack",.eq]) k)
  let [] ← take (StackAccess.caught ++ [.rp,.semi]) l | none
  return .assign ⟨value,d⟩ s tag v seen top

def parse (ts : Tokens) : Option Program :=
  match accessorHead .get ts with
  | none => cross ts
  | some t => assigned t <|> deleteRead t

end JsProof.Test262.StackBorrow
