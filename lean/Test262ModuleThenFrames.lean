import Test262ModuleThenRead

/-!
Function frames consume the exact invocation. For await of a reaction
result the handler executes inside the suspended body. For return await
the consumer instead observes the result delivered to the outer promise.
The counter form verifies the callback and the first generator request.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

namespace Read

open ModuleAsync.Read (take name sameLine)
open ModuleDynamic.Read (endDecl caller boolean)

def ordinary (pre : Prefix) (isArrow : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let (f,t) ← name ts
  guard (fresh pre f)
  let t ← if isArrow then ModuleDynamic.Read.arrow false t else take [.lp,.rp] t
  if let ⟨.lc,_⟩ :: t := t then
    let (returns,t) ← ModuleDynamic.Read.returned t
    guard (returns == isArrow)
    let (p,t) ← direct pre (.ordinary isArrow) t
    let t ← take [.rc] t
    let t ← if isArrow then endDecl t else pure t
    return (p,← take [.semi] (← caller f false t))
  guard isArrow
  let (p,t) ← inner pre (.direct (.ordinary true)) t
  return (p,← report (← caller f false (← endDecl t)))

def suspended (pre : Prefix) (f : String) (gen arrowFn block returns : Bool)
    (ts : Tokens) : Option (Program × Tokens) := do
  let (c,t) ← chain pre (← take [.word "await"] ts)
  if returns then
    let t ← if block then take [.semi,.rc] t else pure t
    let t ← if arrowFn then endDecl t else pure t
    let (items,t) ← handler gen none (← caller f gen t)
    let frame := if gen then Frame.generatorValue else Frame.awaitNamespace
    return (⟨c,frame,items⟩,← report t)
  guard (!gen && block)
  let (items,t) ← handler false none t
  let t ← take [.semi,.rc] t
  let t ← if arrowFn then endDecl t else pure t
  return (⟨c,.awaitHandler,items⟩,← report (← caller f false t))

def asyncArrow (pre : Prefix) (ts : Tokens) : Option (Program × Tokens) := do
  let (f,t) ← name ts
  guard (fresh pre f)
  let t ← ModuleDynamic.Read.arrow true t
  if let ⟨.lc,_⟩ :: t := t then
    let (returns,t) ← ModuleDynamic.Read.returned t
    suspended pre f false true true returns t
  else suspended pre f false true false true t

def asyncFunction (pre : Prefix) (ts : Tokens) : Option (Program × Tokens) := do
  guard (sameLine ts)
  let t ← take [.word "function"] ts
  let (gen,t) := match t with
    | ⟨.star,_⟩ :: t => (true,t)
    | more => (false,more)
  let (f,t) ← name t
  guard (fresh pre f)
  let (ret,t) ← ModuleDynamic.Read.returned (← take [.lp,.rp,.lc] t)
  if let ⟨.word "await",_⟩ :: _ := t then suspended pre f gen false true ret t
  else
    guard (!ret && !gen)
    let (p,t) ← inner pre .asyncSide t
    let t ← caller f false (← take [.rc] (← report t))
    return (p,← take [.semi] t)

def counter (pre : Prefix) (x : String) (ts : Tokens) : Option (Program × Tokens) := do
  let ⟨.word "function",false⟩ :: t ← take [.word "async"] ts | none
  let (f,t) ← name (← take [.star] t)
  guard (fresh pre f && f != x)
  let (request,t) ← chain pre (← take [.lp,.rp,.lc,.word "await"] t)
  let (items,t) ← handler false (some x) t
  let t ← caller f true (← take [.semi,.rc] t)
  let ⟨.arrow,false⟩ :: t ← take [.dot,.word "then",.lp,.lp,.rp] t | none
  let (expected,t) ← expect (← take [.lc,.word "assert",.dot,.word "sameValue",.lp,.word x] t)
  return (⟨request,.generatorCount expected,items⟩,← report (← take [.rc,.rp] t))

def localCount (pre : Prefix) (ts : Tokens) : Option (Program × Tokens) := do
  let (x,t) ← name ts
  guard (fresh pre x)
  let ⟨.number n,_⟩ :: ⟨.semi,_⟩ :: t ← take [.eq] t | none
  if let ⟨.word "async",_⟩ :: _ := t then
    guard (n == 0)
    counter pre x t
  else
    let ⟨.increment,false⟩ :: t ← take [.word "while",.lp,.bang,.word x,.rp,.lc,.word x] t | none
    let (p,t) ← direct pre (.count n) (← take [.semi] t)
    return (p,← take [.rc] t)

end Read

end JsProof.Test262.ModuleThen
