import Test262AsyncPromiseCapabilityLex

/-!
The custom iterator exposes counted next and return methods. The supported rest formal must be forwarded intact. Calling reject with a new Test262Error is a normal call, unlike throwing that exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (take message sameLine)

def declareCounter (name : String) (ts : Tokens) :=
  take [.word "let",.word name,.eq,.number 0,.semi] ts

def postIncrement (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← nextLineRestricted [.increment] (← take [.word name] ts)
  if let some rest := take [.semi] ts then return rest
  -- This is used only before an identifier starting the next statement.
  guard (ts.head?.any (fun token => token.line))
  return ts

def bump (name : String) (ts : Tokens) :=
  postIncrement name ts <|> take [.word name,.addEq,.number 1,.semi] ts

def readIterator (ts : Tokens) : Option Tokens := do
  let ts ← declareCounter "returnCount" (← declareCounter "nextCount" ts)
  let ts ← take [.word "let",.word "iter",.eq,.lc,.lb,.word "Symbol",.dot,.word "iterator",
    .rb,.lp,.rp,.lc] ts
  let ts ← take [.word "return"] (← postIncrement "callCount" ts)
  let ts ← nextLineRestricted [.lc,.word "next",.lp,.rp,.lc] ts
  let ts ← bump "nextCount" (← postIncrement "callCount" ts)
  let ts ← nextLineRestricted [.lc,.word "done",.colon,.word "true",.rc,.semi,
    .rc,.comma,.word "return",.lp,.rp,.lc] (← take [.word "return"] ts)
  let ts ← bump "returnCount" (← postIncrement "callCount" ts)
  nextLineRestricted [.lc,.rc,.semi,.rc,.rc,.semi,.rc,.rc,.semi] (← take [.word "return"] ts)

def throwing (saved : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← arrow [.lc] (← take [.lp,.rp] ts)
  let ts ← take [.word "throw"] (← postIncrement "callCount" ts)
  if saved then return ← nextLineRestricted [.word "thrown",.semi,.rc,.comma] ts
  nextLineRestricted [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.comma] ts

def rejecting : Reader Bool := fun ts => do
  if let some rest := take [.lp,.word "...",.word "args",.rp] ts then
    let rest ← postIncrement "callCount" (← arrow [.lc] rest)
    return (false,← take [.word "reject",.lp,.word "...",.word "args",.rp,.semi,.rc] rest)
  let ts ← postIncrement "callCount" (← arrow [.lc] (← take [.lp,.rp] ts))
  let ⟨.str _,_⟩ :: ts ← take [.word "reject",.lp,.word "new",.word "Test262Error",.lp] ts | none
  return (true,← take [.rp,.rp,.semi,.rc] ts)

def countedConstructor (saved : Bool) : Reader Bool := fun ts => do
  let ts ← postIncrement "callCount" (← take [.word "function",.word "P",.lp,.word "executor",.rp,.lc] ts)
  let ts ← nextLineRestricted [.word "new",.word "Promise",.lp,.lp,.word "_",
    .comma,.word "reject",.rp] (← take [.word "return"] ts)
  let ts ← postIncrement "callCount" (← arrow [.lc] ts)
  let ts ← throwing saved (← take [.word "executor",.lp] ts)
  let (replace,ts) ← rejecting ts
  let ts ← useIntrinsic (← take [.rp,.semi,.rc,.rp,.semi,.rc,.semi] ts)
  return (replace,← take [.word "Promise",.dot,.word "any",.dot,.word "call",
    .lp,.word "P",.comma] ts)

def unexpected (formal : String) : Reader Values.Text := fun ts => do
  let ts ← arrow [.lc] (← take [.rp,.dot,.word "then",.lp,.lp,.rp] ts)
  let (msg,ts) ← diagnostic ts
  return (msg,← arrow [.lc] (← take [.rc,.comma,.lp,.word formal,.rp] ts))

def readAny : Reader File := fun ts => do
  let ts ← declareCounter "callCount" ts
  if let some rest := take [.word "let",.word "thrown",.eq,.word "new",
      .word "Test262Error",.lp,.rp,.semi] ts then
    let (false,rest) ← countedConstructor true rest | none
    let ⟨.number n,_⟩ :: rest ← take [.lb] rest | none
    let (wrong,rest) ← unexpected "error" (← take [.rb] rest)
    let rest ← message (← take [.word "error"] (← same "thrown" rest))
    let (calls,rest) ← sameNumber "callCount" rest
    return (.aborted n calls wrong,← host (← take [.rc,.rp] rest))
  let (replace,ts) ← countedConstructor false (← readIterator ts)
  let (wrong,ts) ← unexpected "reason" (← take [.word "iter"] ts)
  let (n,ts) ← sameNumber "nextCount" ts
  let (returns,ts) ← sameNumber "returnCount" ts
  let (calls,ts) ← sameNumber "callCount" ts
  return (.exhausted replace ⟨n,returns,calls⟩ wrong,← host (← take [.rc,.rp] ts))

end JsProof.Test262.AsyncPromiseCapability
