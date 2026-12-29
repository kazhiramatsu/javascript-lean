import Test262StackProxyRead

/-!
Require the descriptor-in checks, all log index expressions, both target reads and the second assignment, together with every control-flow statement and the entire Script tail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)

open JsProof.Objects.Proxies.Forward (ordinaryLookup)
open JsProof.Objects.Proxies.Forward.Mutations (API)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open StackAccess (accessorHead same)
open StackProbe (stk)

def readString (expr : List Lexeme) (ts : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← string (← same expr ts)
  return (v,← message t)

def readBool (expr : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let (v,t) ← boolean (← same expr ts)
  return (v,← message t)

def atIndex (expr : List Lexeme) (i : Nat) := expr ++ [.lb,.number i,.rb]

def initialCheck (ts : Tokens) : Option (InitialCheck × Tokens) := do
  let first := atIndex [.word "trapLog"] 0
  let (n,t) ← numberLit (← take [.word "assert",.lp,.word "trapLog",.dot,.word "length",.word ">="] ts)
  let (x,u) ← readString (atIndex first 0) (← message t)
  let (y,r) ← readString (atIndex first 1) u
  return (⟨n,x,y⟩,r)

def here (name i : String) : List Lexeme := [.word name,.lb,.word i,.rb]

def loop (name i tag : String) : List Lexeme :=
  [.word "for",.lp,.word "var",.word i,.eq,.number 0,.semi,.word i,.word "<",.word name,.dot,
   .word "length",.semi,.increment,.word i,.rp,.lc,.word "if",.lp] ++ atIndex (here name i) 0 ++
   [.same,.str (ascii tag),.rp,.lc]

def watch (array i : String) (ts : Tokens) : Option (SetterCheck × Tokens) := do
  let t ← take ([.word "var",.word "sawSet",.eq,.word "false",.semi] ++ loop array i "set" ++
    [.word "sawSet",.eq,.word "true",.semi]) ts
  let row := here array i
  let (k,u) ← readString (atIndex row 1) t
  let (v,r) ← readString (atIndex row 2) u
  let (s,l) ← readBool [.word "sawSet"] (← take [.rc,.rc] r)
  return (⟨k,v,s⟩,l)

def wrapRead (ts : Tokens) : Option Program := do
  let t ← ownTrap "trapLog" (← take (arrayHead "trapLog" ++ proxy "p" ++ allow StackAccess.proto) ts)
  let (v,u) ← sent "p" (← close false (← setTrap "trapLog" false t))
  let (peek,r) ← initialCheck u
  let (s,[]) ← watch "trapLog" "i" r | none
  return .wrap v peek s

def descField (name : String) : List Lexeme := [.word "passedDesc",.dot,.word name]
def contains (name : String) : List Lexeme := [.str (ascii name),.word "in",.word "passedDesc"]

def definition (ts : Tokens) : Option (Definition × Tokens) := do
  let k ← take ([.word "var",.word "lastDefine",.eq,.word "null",.semi] ++ loop "trapLog" "i" "define" ++
    [.word "lastDefine",.eq] ++ here "trapLog" "i" ++ [.semi,.rc,.rc,.word "assert",.dot,
    .word "notSameValue",.lp,.word "lastDefine",.comma,.word "null"]) ts
  let (name,t) ← readString (atIndex [.word "lastDefine"] 1) (← message k)
  let i ← take ([.word "var",.word "passedDesc",.eq] ++ atIndex [.word "lastDefine"] 2 ++ [.semi]) t
  let (v,j) ← readString (descField "value") i
  let (w,l) ← readBool (descField "writable") j
  let (e,m) ← readBool (descField "enumerable") l
  let (c,n) ← readBool (descField "configurable") m
  let (g,r) ← readBool (contains "get") n
  let (s,q) ← readBool (contains "set") r
  let (x,u) ← readString [.word "target1",.dot,.word "stack"] q
  return (⟨name,v,w,e,c,g,s,x⟩,u)

def readFirst (ts : Tokens) : Option (Text × InitialCheck × Definition × Tokens) := do
  let i ← take (arrayHead "trapLog" ++ [.word "var",.word "target1",.eq,.lc,.rc,.semi] ++
    proxy "p1" ++ allow [.word "target1"]) ts
  let (v,t) ← sent "p1" (← close true (← defineTrap (← ownTrap "trapLog" i)))
  let (peek,r) ← initialCheck t
  let (d,u) ← definition r
  return (v,peek,d,u)

def readSecond (ts : Tokens) : Option (Text × Text × SetterCheck × Text) := do
  let (s,j) ← string (← take (arrayHead "trapLog2" ++ [.word "var",.word "target2",.eq,.lc,.word "stack",.colon]) ts)
  let k ← take ([.rc,.semi] ++ proxy "p2" ++ allow [.word "target2"]) j
  let m ← setTrap "trapLog2" true (← ownTrap "trapLog2" k)
  let (w,n) ← sent "p2" (← close true m)
  let (checked,u) ← watch "trapLog2" "j" n
  let (result,[]) ← readString [.word "target2",.dot,.word "stack"] u | none
  return (s,w,checked,result)

def both (ts : Tokens) : Option Program := do
  let (v,peek,d,t) ← readFirst ts
  let (s,w,checks,x) ← readSecond t
  return .pair v peek d s w checks x

def parse (ts : Tokens) : Option Program := do
  let t ← accessorHead .set ts
  rejects t <|> sudden t <|> wrapRead t <|> both t

end JsProof.Test262.StackProxy
