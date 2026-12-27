import Test262PromiseFlowReadCore

/-!
Resolve getter clients allocate all native inputs before changing Promise.resolve. Both three-element probes read the actual order and the numeric or string assertion operands. The getter forwarding call and receiver must be exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow.Read
open PromiseMethod (take message)
open Values

def savedResolve (ts : Tokens) :=
  take [.word "var",.word "resolve",.eq,.word "Promise",.dot,.word "resolve",.semi] ts

def forward (ts : Tokens) : Option Tokens := do
  take [.word "resolve",.dot,.word "apply",.lp,.word "Promise",.comma,.word "arguments",
    .rp,.semi] (← ret ts)

def seed (name : String) : Reader Seed := fun ts => do
  let ⟨.word k,_⟩ :: ⟨.lp,_⟩ :: ⟨.number n,_⟩ :: t ←
    take [.word "var",.word name,.eq,.word "Promise",.dot] ts | none
  guard (k == "resolve" || k == "reject")
  return (.ready (k == "reject") n,← take [.rp,.semi] t)

def seeds : Reader (List Seed) := fun ts => do
  if let some (a,t) := seed "p1" ts then
    let (b,t) ← seed "p2" t
    let (c,t) ← seed "p3" t
    let (d,t) ← seed "p4" t
    return ([a,b,c,d],t)
  return ([],ts)

def cached (ts : Tokens) : Option File := do
  let (xs,t) ← seeds ts
  let t ← countDecl "callCount" (← countDecl "getCount" (← savedResolve t))
  let t ← define "Promise" "resolve" t
  let t ← take [.word "configurable",.colon,.word "true",.comma] t
  let t ← increment "getCount" (← getter t)
  let t ← take [.word "function",.lp,.rp,.lc] (← ret t)
  let t ← forward (← increment "callCount" t)
  let t ← endProperty (← take [.rc,.semi] t)
  let (op,t) ← method none t
  let t ← if xs.isEmpty then take [.lb,.rb] t else
    take [.lb,.word "p1",.comma,.word "p2",.comma,.word "p3",.comma,.word "p4",.rb] t
  finish op (.getter xs) [.gets,.calls] t

def lengthCheck (name : String) : Reader Nat := fun ts => do
  let ⟨.number n,_⟩ :: t ← take [.word name,.dot,.word "length",.comma] (← assertSame ts) | none
  return (n,← message t)

def pairCheck (a b : String) (ts : Tokens) : Option Tokens := do
  message (← take [.word a,.comma,.word b] (← assertSame ts))

def kindCheck (name : String) : Reader Text := fun ts => do
  let ⟨.str v,_⟩ :: t ← take [.word "typeof",.word name,.comma] (← assertSame ts) | none
  return (v,← message t)

def shiftStart (suffix : String) (ts : Tokens) : Option Tokens := do
  let t ← countDecl "callCount" ts
  take [.word "var",.word ("current"++suffix),.eq,.word "p1",.semi,
    .word "var",.word ("next"++suffix),.eq,.word "p2",.semi,
    .word "var",.word ("afterNext"++suffix),.eq,.word "p3",.semi] t

def shift (suffix : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word ("current"++suffix),.eq,.word ("next"++suffix),.semi,
    .word ("next"++suffix),.eq,.word ("afterNext"++suffix),.semi,
    .word ("afterNext"++suffix),.eq,.word "null",.semi] ts
  increment "callCount" t

def onResolve : Reader Probe := fun ts => do
  let t ← shiftStart "" (← savedResolve ts)
  let t ← take [.word "Promise",.dot,.word "resolve",.eq,.word "function",.lp,
    .word "nextValue",.rp,.lc] t
  let t ← pairCheck "nextValue" "current" t
  let (n,t) ← lengthCheck "arguments" t
  let t ← pairCheck "this" "Promise" t
  let t ← forward (← shift "" t)
  return (.resolve n,← take [.rc,.semi] t)

def onThen : Reader Probe := fun ts => do
  let t ← shiftStart "This" ts
  let t ← take [.word "p1",.dot,.word "then",.eq,.word "p2",.dot,.word "then",.eq,
    .word "p3",.dot,.word "then",.eq,.word "function",.lp,.word "a",.comma,.word "b",.rp,.lc] t
  let (ta,t) ← kindCheck "a" t
  let (sa,t) ← lengthCheck "a" t
  let (tb,t) ← kindCheck "b" t
  let (sb,t) ← lengthCheck "b" t
  let (count,t) ← lengthCheck "arguments" t
  let t ← shift "This" (← pairCheck "this" "currentThis" t)
  return (.thenCall ta sa tb sb count,← take [.rc,.semi] t)

def refId : Reader Nat
  | ⟨.word "p1",_⟩ :: ts => some (1,ts)
  | ⟨.word "p2",_⟩ :: ts => some (2,ts)
  | ⟨.word "p3",_⟩ :: ts => some (3,ts)
  | _ => none

def ordered (ts : Tokens) : Option File := do
  let t ← pending "p3" (← pending "p2" (← pending "p1" ts))
  let (probe,t) ← onResolve t <|> onThen t
  let (op,t) ← method none t
  let (i,t) ← refId (← take [.lb] t)
  let (j,t) ← refId (← take [.comma] t)
  let (k,t) ← refId (← take [.comma] t)
  finish op (.ordered probe [i,j,k]) [.calls] (← take [.rb] t)

end JsProof.Test262.PromiseFlow.Read
