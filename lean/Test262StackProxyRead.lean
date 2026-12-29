import Test262StackProxyRun
import Test262StackProbeRead

/-!
Require the actual handler bodies, preserved receiver order, source call identities, fresh Sentinel throw and checked return statements. Restricted productions check the first token after throw and return for a line break, including one inside comments.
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

def lexStep (line : Bool) (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '>', '='::more => some (.symbol (.word ">="),more)
  | _,_ => StackAccess.read line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← lexStep line c cs
    let rest ← scan n part.after tail
    return part.emit line rest

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match scan (input.length+1) false input with
  | none => reject "stack-proxy" "unsupported token"
  | some ts => .ok ts

def proxy (name : String) : List Lexeme :=
  [.word "var",.word name,.eq,.word "new",.word "Proxy",.lp]

def sent (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← string (← take [.word "set",.dot,.word "call",.lp,.word name,.comma] ts)
  return (v,← take [.rp,.semi] t)

def falseOrThrow (raised : Bool) (ts : Tokens) : Option Tokens := do
  if raised then
    let ⟨.word "new",false⟩::t ← take [.word "throw"] ts | none
    take [.word "Sentinel",.lp,.rp,.semi] t
  else
    let ⟨.word "false",false⟩::t ← take [.word "return"] ts | none
    take [.semi] t

def errorCall (name method : String) (raised : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let kind := if raised then "Sentinel" else "TypeError"
  let t ← falseOrThrow raised (← take [.comma,.lc,.word method,.colon,.word "function",.lp,.rp,.lc] ts)
  let (v,u) ← sent name (← take [.rc,.comma,.rc,.rp,.semi,.word "assert",.dot,.word "throws",.lp,
    .word kind,.comma,.word "function",.lp,.rp,.lc] t)
  return (v,← message (← take [.rc] u))

def errorTail (d w : String) (raised : Bool) (ts : Tokens) : Option (Text × Text × Text) := do
  let (v,t) ← errorCall d "defineProperty" raised (← take (proxy d ++ [.lc,.rc]) ts)
  let (s,u) ← string (← take (proxy w ++ [.lc,.word "stack",.colon]) t)
  let (k,[]) ← errorCall w "set" raised (← take [.rc] u) | none
  return (v,s,k)

def rejects (ts : Tokens) : Option Program := do
  let (v,s,w) ← errorTail "pA" "pB" false ts
  return .reject v s w

def sudden (ts : Tokens) : Option Program := do
  let (a,t) ← errorCall "pA" "getOwnPropertyDescriptor" true (← take
    ([.word "function",.word "Sentinel",.lp,.rp,.lc,.rc] ++ proxy "pA" ++ [.lc,.rc]) ts)
  let (v,s,w) ← errorTail "pB" "pC" true t
  return .throws a v s w

def arrayHead (name : String) : List Lexeme :=
  [.word "var",.word name,.eq,.lb,.rb,.semi]

def allow (target : List Lexeme) : List Lexeme :=
  target ++ [.comma,.word "allowProxyTraps",.lp,.lc]

def append (array tag : String) : List Lexeme :=
  [.word array,.dot,.word "push",.lp,.lb,.str (ascii tag),.comma,.word "key"]

def ownTrap (array : String) (ts : Tokens) : Option Tokens := do
  let ⟨.word "Object",false⟩::t ← take ([.word "getOwnPropertyDescriptor",.colon,.word "function",
    .lp,.word "t",.comma,.word "key",.rp,.lc] ++ append array "gOPD" ++
    [.rb,.rp,.semi,.word "return"]) ts | none
  take [.dot,.word "getOwnPropertyDescriptor",.lp,.word "t",.comma,.word "key",.rp,.semi,.rc,.comma] t

def defineTrap (ts : Tokens) : Option Tokens := do
  let ⟨.word "Reflect",false⟩::t ← take ([.word "defineProperty",.colon,.word "function",.lp,.word "t",
    .comma,.word "key",.comma,.word "desc",.rp,.lc] ++ append "trapLog" "define" ++
    [.comma,.word "desc",.rb,.rp,.semi,.word "return"]) ts | none
  take [.dot,.word "defineProperty",.lp,.word "t",.comma,.word "key",.comma,.word "desc",.rp,.semi,.rc] t

def setTrap (array : String) (writes : Bool) (ts : Tokens) : Option Tokens := do
  let body := if writes then [Lexeme.word "t",.lb,.word "key",.rb,.eq,.word "value",.semi] else []
  let ⟨.word "true",false⟩::t ← take ([.word "set",.colon,.word "function",.lp,.word "t",.comma,
    .word "key",.comma,.word "value",.rp,.lc] ++ append array "set" ++
    [.comma,.word "value",.rb,.rp,.semi] ++ body ++ [.word "return"]) ts | none
  take [.semi,.rc] t

def close (label : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.rc] ts
  let k ← if label then do
      let (_,u) ← string (← take [.comma] t)
      pure u
    else pure t
  take [.rp,.rp,.semi] k

end JsProof.Test262.StackProxy
