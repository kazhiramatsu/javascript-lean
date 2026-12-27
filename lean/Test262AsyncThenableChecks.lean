import Test262AsyncThenableSetup

/-!
Read the actual assert, helper and early-return guard expressions. An optional diagnostic is inert quoted text. A nonempty $DONE message must remain truthy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open AsyncPromiseIter (take quoted number asciiKey)

def field : Reader Field
  | ⟨.word "status",_⟩::ts => some (.status,ts)
  | ⟨.word "value",_⟩::ts => some (.value,ts)
  | ⟨.word "reason",_⟩::ts => some (.reason,ts)
  | _ => none

def index : Reader Nat := fun ts => do
  let (n,ts) ← number (← take [.lb] ts)
  return (n,← take [.rb] ts)

def parameter : List String → Tokens → Option Tokens
  | [x],ts => take [.word x] ts
  | _,_ => none

def focus (s : Scope) (args : List String) : Reader Focus := fun ts => do
  if let some rest := take [.word "callCount"] ts then
    guard s.counter
    return (.counter,rest)
  if let some rest := take [.word "sequence",.dot,.word "length"] ts then
    guard s.sequence.isSome
    return (.sequenceLength,rest)
  let ts ← parameter args ts
  if let some tail := take [.dot,.word "errors"] ts then
    if let some rest := take [.dot,.word "length"] tail then return (.errorsLength,rest)
    let (n,rest) ← index tail
    return (.error n,rest)
  if let some rest := take [.dot,.word "length"] ts then return (.arrayLength,rest)
  if let some (i,tail) := index ts then
    if let some rest := take [.dot] tail then
      let (key,rest) ← field rest
      return (.field i key,rest)
    return (.index i,tail)
  return (.payload,ts)

def endCheck (ts : Tokens) : Option Tokens := do
  if let some rest := take [.comma] ts then
    let (_,rest) ← quoted rest
    return ← take [.rp,.semi] rest
  take [.rp,.semi] ts

def assertion (s : Scope) (args : List String) : Reader Check := fun ts => do
  if let some rest := take [.word "assert",.lp] ts then
    let rest ← parameter args rest
    let rest ← take [.word "instanceof",.word "AggregateError"] rest
    return (.aggregate,← endCheck rest)
  let rest ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (key,rest) ← focus s args rest
  let (v,rest) ← value s (← take [.comma] rest)
  return (.same key v,← endCheck rest)

def helperCheck (s : Scope) (args : List String) : Reader Check := fun ts => do
  if let some rest := take [.word "checkSequence",.lp,.word "sequence",.rp,.semi] ts then
    guard s.sequence.isSome
    return (.sequence,rest)
  let ts ← parameter args (← take [.word "checkSettledPromises",.lp] ts)
  let ts ← take [.comma,.lb,.lc,.word "status",.colon] ts
  if let some rest := take [asciiKey "rejected",.comma,.word "reason",.colon] ts then
    let (v,rest) ← value s rest
    return (.settled (.rejected v),← take [.rc,.rb,.rp,.semi] rest)
  let rest ← take [asciiKey "fulfilled",.comma,.word "value",.colon] ts
  let (v,rest) ← value s rest
  return (.settled (.fulfilled v),← take [.rc,.rb,.rp,.semi] rest)

def reportedError : Reader Values.Text := fun ts => do
  let (msg,ts) ← quoted (← take [.word "$DONE",.lp] ts)
  guard (!msg.isEmpty)
  return (msg,← take [.rp,.semi] ts)

def guarded (s : Scope) (args : List String) : Reader Check := fun ts => do
  let ts ← parameter args (← take [.word "if",.lp] ts)
  let (v,ts) ← value s (← take [.word "!=="] ts)
  let (msg,ts) ← reportedError (← take [.rp,.lc] ts)
  return (.strict v msg,← take [.word "return",.semi,.rc] ts)

def checks (s : Scope) (args : List String) : Nat → Reader (List Check)
  | 0,_ => none
  | n+1,ts => do
    if (take [.rc] ts).isSome || (take [.word "$DONE"] ts).isSome then return ([],ts)
    let (a,ts) ← assertion s args ts <|> helperCheck s args ts <|> guarded s args ts
    let (xs,ts) ← checks s args n ts
    return (a::xs,ts)

end JsProof.Test262.AsyncThenable
