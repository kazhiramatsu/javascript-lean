import Test262AsyncDelegateSyntax

/-!
The reader creates the descriptor tree, including hooks which must stay
unobserved. Synchronous methods in this fragment can throw or return a
primitive. Successful synchronous iteration is a different profile.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Destructuring.Read (take)

def throwingMethod (reason : Bool) (ts : Tokens) : Option Tokens := do
  take [.rc] (← raiseReason reason (← take [.lp,.rp,.lc] ts))

def resultFields (reason : Bool) (ts : Tokens) : Option (Fields × Tokens) := do
  if let some ts := take [.word "get",.word "done"] ts then
    return ({done := .getter .raises},← throwingMethod reason ts)
  if let some ts := take [.word "done",.colon,.word "true",.comma,.word "get",.word "value"] ts then
    return ({done := .data (.flag true),value := .getter .raises},← throwingMethod reason ts)
  if let some ts := take [.word "get",.word "then"] ts then
    return ({thenKey := .getter .raises},← throwingMethod reason ts)
  let ts ← take [.word "then"] ts
  if let some ts := take [.colon] ts then
    let (x,ts) ← atom ts
    let ⟨.number n,_⟩ :: ts ← take [.comma,.word "value",.colon] ts | none
    let more ← take [.comma,.word "done",.colon,.word "false"] ts
    return ({thenKey := .data x,done := .data (.flag false),value := .data (.num n)},more)
  return ({thenKey := .method .raises},← throwingMethod reason ts)

def nextFields (reason : Bool) (ts : Tokens) : Option (Fields × Tokens) := do
  if let some ts := take [.word "get",.word "next"] ts then
    return ({next := .getter .raises},← throwingMethod reason ts)
  let ts ← take [.word "next"] ts
  if let some ts := take [.colon] ts then
    let (x,ts) ← atom ts
    return ({next := .data x},ts)
  let ts ← take [.lp,.rp,.lc] ts
  if let some rest := raiseReason reason ts then
    return ({next := .method .raises},← take [.rc] rest)
  let ts ← returning ts
  if let some ts := take [.lc] ts then
    let (fields,ts) ← resultFields reason ts
    let ts ← take [.rc] ts
    return ({fields with next := .method .result},← take [.rc] ((take [.semi] ts).getD ts))
  let (x,ts) ← atom ts
  -- The shared promise payload has primitive strings and numeric values,
  -- while a fresh symbol as a direct await operand has no representation.
  match x with
  | .empty | .symbol _ => none
  | _ => return ({next := .method (.literal x)},← take [.semi,.rc] ts)

def sourceGetter (calls reason : Bool) (ts : Tokens) : Option (Member × Tokens) := do
  let ts ← take [.lp,.rp,.lc] ts
  if let some rest := raiseReason reason ts then return (.getter .raises,← take [.rc] rest)
  if let some rest := raiseTest ts then return (.getter .trap,← take [.rc] rest)
  guard calls
  let ts ← returning (← take [.word "calls",.addEq,.number 1,.semi] ts)
  let ⟨.word v,_⟩ :: rest := ts | none
  guard (v = "null" ∨ v = "undefined")
  return (.getter (.count (v == "undefined")),← take [.semi,.rc] rest)

def member (asynchronous calls reason : Bool) (ts : Tokens) :
    Option (Member × Fields × Tokens) := do
  let name := if asynchronous then "asyncIterator" else "iterator"
  let getter := take [.word "get"] ts
  let ts ← take [.lb,.word "Symbol",.dot,.word name,.rb] (getter.getD ts)
  if getter.isSome then
    let (x,ts) ← sourceGetter calls reason ts
    return (x,{},ts)
  if let some ts := take [.colon] ts then
    let (x,ts) ← atom ts
    return (.data x,{},ts)
  let ts ← take [.lp,.rp,.lc] ts
  if let some rest := raiseReason reason ts then
    return (.method .raises,{},← take [.rc] rest)
  let ts ← returning ts
  if let some ts := take [.lc] ts then
    guard asynchronous
    let (f,ts) ← nextFields reason ts
    return (.method .iterator,f,← take [.rc,.semi,.rc] ts)
  let (x,ts) ← atom ts
  guard (x ≠ .empty)
  return (.method (.literal x),{},← take [.semi,.rc] ts)

def numberTrap (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "Number",.dot,.word "prototype",.dot,.word "then",.eq,
    .word "function",.lp,.rp,.lc] ts
  take [.rc,.semi] (← raiseTest ts)

def setup (ts : Tokens) : Option (Setup × Tokens) := do
  let poison := numberTrap ts
  let ts := poison.getD ts
  let calls := take [.word "var",.word "calls",.eq,.number 0,.semi] ts
  let ts := calls.getD ts
  let reason := take [.word "var",.word "reason",.eq,.lc,.rc,.semi] ts
  let ts ← take [.word "var",.word "obj",.eq,.lc] (reason.getD ts)
  let (sync,ts) := match member false calls.isSome reason.isSome ts with
    | some (x,_,more) => (x,more)
    | none => (.absent,ts)
  let (a,fields,ts) ← if sync = .absent then member true calls.isSome reason.isSome ts
    else match take [.comma] ts with
      | some more => member true calls.isSome reason.isSome more
      | none => some (.absent,{},ts)
  let rest ← take [.rc,.semi] ts
  return (⟨calls.isSome,reason.isSome,poison.isSome,{fields with sync,asynchronous := a}⟩,rest)

end JsProof.Test262.AsyncDelegate
