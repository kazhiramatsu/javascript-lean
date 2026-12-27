import Test262AsyncYieldStarReadResult

/-!
The source can define a direct iterator method or competing symbol getters. For sync fallback, null must actually be returned by the async getter. The two reachable dynamic method results suspend once and then finish.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncYieldStar.Read
open Values (Text)
open Destructuring.Read (take)
open AsyncDelegate (returning)

def symbol : Reader Bool
  | ⟨.lb,_⟩ :: ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "asyncIterator",_⟩ :: ⟨.rb,_⟩ :: t =>
    some (true,t)
  | ⟨.lb,_⟩ :: ⟨.word "Symbol",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "iterator",_⟩ :: ⟨.rb,_⟩ :: t =>
    some (false,t)
  | _ => none

def counter (ts : Tokens) : Option ((Method × Text) × Tokens) := do
  let ⟨.word x,_⟩ :: t ← take [.word "var"] ts | none
  let op ← if x == times .next then some Method.next else if x == times .leave then some Method.leave
    else if x == times .raise then some Method.raise else none
  let t ← take [.eq,.number 0,.semi] t
  let (iterator,t) ← name (← returning t)
  return ((op,iterator),t)

def lead (ts : Tokens) : Option (Origin × Tokens) := do
  let (getNext,t) ← log false false (← getter "next" ts)
  let t ← take [.word "function",.lp,.rp,.lc] (← returning t)
  let (value,t) ← text (← take [.lc,.word "value",.colon] (← returning t))
  let t ← take [.comma,.word "done",.colon,.word "false",.rc,.semi,.rc,.semi,.rc] t
  return (.method getNext value,t)

def direct (ts : Tokens) : Option (Setup × Tokens) := do
  let (mode,t) ← symbol ts
  let ((op,n),t) ← counter (← take [.lp,.rp,.lc] t)
  guard (op != .next)
  let (origin,t) ← lead t
  let ((sites,a,b),t) ← runMethod mode op t
  return (⟨mode,op,origin,n,sites,a,b⟩,t)

def computed (ts : Tokens) : Option (Setup × Tokens) := do
  let (false,t) ← symbol (← take [.word "get"] ts) | none
  let t ← take [.lp,.rp,.lc] t
  if let some (trap,t) := log false false t then
    let (true,t) ← symbol (← take [.rc,.comma,.word "get"] t) | none
    let (pair,t) ← details false (← take [.lp,.rp,.lc] t)
    let ((.next,n),t) ← counter t | none
    let ((sites,a,b),t) ← runMethod true .next t
    return (⟨true,.next,.getters pair trap,n,sites,a,b⟩,← take [.semi,.rc] t)
  let (pair,t) ← details false t
  let ((.next,n),t) ← counter t | none
  let ((sites,a,b),t) ← runMethod false .next t
  let (true,t) ← symbol (← take [.semi,.rc,.comma,.word "get"] t) | none
  let (trap,t) ← log false false (← take [.lp,.rp,.lc] t)
  return (⟨false,.next,.getters pair trap,n,sites,a,b⟩,← take [.word "null",.semi,.rc]
    (← returning t))

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let t ← take [.word "var",.word "log",.eq,.lb,.rb,.semi,.word "var",.word "obj",.eq,.lc] ts
  let (s,t) ← computed t <|> direct t
  guard (!s.answer1.done && s.answer2.done)
  return (s,← take [.rc,.semi] t)

def body (ts : Tokens) : Option (Body × Tokens) := do
  let (before,t) ← log false false ts
  let capture := take [.word "var",.word "v",.eq] t
  let ⟨.star,false⟩ :: t ← take [.word "yield"] (capture.getD t) | none
  let t ← take [.word "obj",.semi] t
  if !capture.isSome then return (⟨before,none⟩,t)
  let (after,t) ← label t
  let t ← take [.comma,.word "value",.colon,.word "v",.rc,.rp,.semi] t
  let (out,t) ← text (← returning t)
  return (⟨before,some (after,out)⟩,← take [.semi] t)

end JsProof.Test262.AsyncYieldStar.Read
