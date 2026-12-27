import Test262AsyncYieldStarLex

/-!
The two result objects may have distinct receiver names, labels and data values. The thenable body can call its resolve parameter once. The post-increment on the closed counter cannot cross a line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar.Read
open Values (Text)
open Destructuring.Read (take)
open AsyncDelegate (returning)

def text : Reader Text
  | ⟨.str s,_⟩ :: rest => some (s,rest)
  | _ => none

def bool : Reader Bool
  | ⟨.word "true",_⟩ :: rest => some (true,rest)
  | ⟨.word "false",_⟩ :: rest => some (false,rest)
  | _ => none

def number : Reader Nat
  | ⟨.number n,_⟩ :: rest => some (n,rest)
  | _ => none

def name (ts : Tokens) : Option (Text × Tokens) := do
  text (← take [.lc,.word "name",.colon] ts)

def label (ts : Tokens) : Option (Text × Tokens) := do
  name (← take [.word "log",.dot,.word "push",.lp] ts)

def log (receiver args : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← label ts
  let t ← if receiver then take [.comma,.word "thisValue",.colon,.word "this"] t else some t
  let t ← if args then take [.comma,.word "args",.colon,.lb,.word "...",.word "arguments",.rb] t
      else some t
  return (s,← take [.rc,.rp,.semi] t)

def details (parameter : Bool) (ts : Tokens) : Option (Pair × Tokens) := do
  let (get,t) ← log true false ts
  let t ← take [.word "function",.lp] (← returning t)
  let t ← if parameter then take [.word "resolve"] t else some t
  let (call,t) ← log true true (← take [.rp,.lc] t)
  return (⟨get,call⟩,t)

def getter (key : String) :=
  take [.comma,.word "get",.word key,.lp,.rp,.lc]

def result (wrapper : Option Wrapper) (ts : Tokens) : Option (ResultObject × Tokens) := do
  let (n,t) ← name ts
  let (vLabel,t) ← log true false (← getter "value" t)
  let (value,t) ← text (← returning t)
  let (dLabel,t) ← log true false (← getter "done" (← take [.semi,.rc] t))
  let (done,t) ← bool (← returning t)
  return (⟨wrapper,n,vLabel,value,dLabel,done⟩,← take [.semi,.rc,.rc] t)

def response (asyncMode : Bool) (ts : Tokens) : Option (ResultObject × Tokens) := do
  let t ← returning ts
  if asyncMode then
    let (n,t) ← name t
    let (sites,t) ← details true (← getter "then" t)
    let (obj,t) ← result (some ⟨n,sites⟩) (← take [.word "resolve",.lp] t)
    return (obj,← take [.rp,.semi,.rc,.semi,.rc,.rc,.semi] t)
  let (obj,t) ← result none t
  return (obj,← take [.semi] t)

def method : Reader Method
  | ⟨.word "next",_⟩ :: t => some (.next,t)
  | ⟨.word "throw",_⟩ :: t => some (.raise,t)
  | ⟨.word "return",_⟩ :: t => some (.leave,t)
  | _ => none

def times (op : Method) := op.name ++ "Count"

def runMethod (asyncMode : Bool) (op : Method) (ts : Tokens) :
    Option ((Pair × ResultObject × ResultObject) × Tokens) := do
  let (sites,t) ← details false (← getter op.name ts)
  let ⟨.increment,false⟩ :: t ← take [.word (times op)] t | none
  let t ← take [.semi,.word "if",.lp,.word (times op),.word "==",.number 1,.rp,.lc] t
  let (first,t) ← response asyncMode t
  let (second,t) ← response asyncMode (← take [.rc] t)
  let t ← take [.rc,.semi,.rc,.rc,.semi,.rc] t
  return ((sites,first,second),t)

end JsProof.Test262.AsyncYieldStar.Read
