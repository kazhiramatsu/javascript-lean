import Test262AsyncPromiseInvokeSetup

/-!
A meaningful rejection branch must contain at least one assertion.
An immediate $DONE inside this branch and a separate reporting reaction
are distinct. Both forms consume the complete remainder of the Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open AsyncPromiseIter (take quoted noBreak number)
open AsyncPromiseIter.Decode (parameters arrowHead)

def unexpected : Reader Unexpected := fun ts => do
  let fn := take [.word "function",.lp,.rp] ts
  let ts ← match fn with
    | some rest => some rest
    | none => do take [.arrow] (← noBreak (← take [.lp,.rp] ts))
  let block := take [.lc] ts
  guard (fn.isNone || block.isSome)
  let ts := block.getD ts
  if let some rest := throwTest ts then
    guard block.isSome
    return (.throwError,← take [.rc] rest)
  let (msg,ts) ← quoted (← take [.word "$DONE",.lp] ts)
  guard (!msg.isEmpty)
  return (.reportFailure,← take (if block.isSome then [.rp,.semi,.rc] else [.rp]) ts)

def handler : Reader String := fun ts => do
  if let some ts := take [.word "function"] ts then
    let (some name,ts) ← parameters ts | none
    return (name,← take [.lc] ts)
  let (some name,ts) ← arrowHead ts | none
  return (name,← take [.arrow,.lc] (← noBreak ts))

def outer (s : Scope) (arg : String) : Reader Reason := fun ts => do
  let (name,reason) ← s.reference
  guard (arg != name)
  return (reason,← take [.word name] ts)

def assertion (s : Scope) (arg : String) : Reader Assertion := fun ts => do
  if let some rest := take [.word "assert",.lp,.word arg,.word "instanceof",.word "TypeError",
      .rp,.semi] ts then return (.typeError,rest)
  if let some rest := take [.word "if",.lp,.word arg,.word "!=="] ts then
    let (value,rest) ← outer s arg rest
    let rest ← throwTest (← take [.rp,.lc] rest)
    return (.strict value,← take [.rc] rest)
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  if let some rest := take [.word "nextCount",.comma] ts then
    guard s.countNext
    let (n,tail) ← number rest
    return (.advances n,← take [.rp,.semi] tail)
  if let some rest := take [.word "returnCount",.comma] ts then
    guard s.countReturn
    let (n,tail) ← number rest
    return (.closes n,← take [.rp,.semi] tail)
  let (value,tail) ← outer s arg (← take [.word arg,.comma] ts)
  return (.sameValue value,← take [.rp,.semi] tail)

def rest (s : Scope) (arg : String) : Nat → Tokens → Option (List Assertion × Route)
  | 0,_ => none
  | n+1,ts => do
    if let some [] := take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
        .rp,.semi] ts then return ([],.chain)
    if let some [] := take [.word "$DONE",.lp,.rp,.semi,.rc,.rp,.semi] ts then
      return ([],.inlineReport)
    let (test,ts) ← assertion s arg ts
    let (tail,route) ← rest s arg n ts
    return (test :: tail,route)

def parse (ts : Tokens) : Option File := do
  let (s,ts) ← preamble ts
  let ((op,input),ts) ← combinator s ts
  let (yes,ts) ← unexpected ts
  let (arg,ts) ← handler (← take [.comma] ts)
  let (test,ts) ← assertion s arg ts
  let (checks,mode) ← rest s arg 12 ts
  return ⟨op,s.dispatch,input,yes,test,checks,mode⟩

end JsProof.Test262.AsyncPromiseInvoke
