import Test262AsyncThenableLex

/-!
Lexical roles distinguish the executor's resolve from the enclosing resolve.
The deferred closure must have no formals and can only use bindings that
exist in its enclosing method. The inner promise always fulfills with
undefined, so only the installed fulfillment reaction can run. The return
value of the thenable method is unused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open AsyncPromiseIter (take noBreak number)

structure Roles where
  resolves : Bool := false
  rejects : Bool := false

def roles : List String → Option Roles
  | ["resolve"] => some ⟨true,false⟩
  | ["_","reject"] => some ⟨false,true⟩
  | ["resolve","reject"] => some ⟨true,true⟩
  | _ => none

def arguments (ts : Tokens) : Option (Roles × Tokens) := do
  let (xs,ts) ← names ts
  return (← roles xs,ts)

def invocation (s : Scope) (params : Roles) : Reader Action := fun ts => do
  let (name,ts) ← word ts
  let reject := name == "reject"
  guard ((reject && params.rejects) || (name == "resolve" && params.resolves))
  let ts ← take [.lp] ts
  let (arg,ts) ← if let some rest := take [.rp] ts then pure (Async.undef,rest) else do
    let (arg,ts) ← value s ts
    pure (arg,← take [.rp] ts)
  return (.invoke (if reject then .rejected arg else .fulfilled arg),ts)

def readAction (s : Scope) (params : Roles) : Reader Action := fun ts => do
  if let some rest := take [.word "callCount"] ts then
    guard s.counter
    return (.increment,← take [.increment] (← noBreak rest))
  if let some rest := take [.word "sequence",.dot,.word "push",.lp] ts then
    guard s.sequence.isSome
    let (n,rest) ← number rest
    return (.push n,← take [.rp] rest)
  invocation s params ts

def statements (s : Scope) (params : Roles) : Nat → Reader (List Action)
  | 0,_ => none
  | n+1,ts => do
    if (take [.rc] ts).isSome || (take [.word "throw"] ts).isSome then return ([],ts)
    let (a,ts) ← readAction s params ts
    let (xs,ts) ← statements s params n (← take [.semi] ts)
    return (a::xs,ts)

def script (s : Scope) (params : Roles) : Form → Reader (List Action)
  | .short,ts => do
    let (a,ts) ← invocation s params ts
    return ([a],ts)
  | .block,ts => do
    let (xs,ts) ← statements s params 13 ts
    return (xs,← take [.rc] ts)

def resolvesOnce : List Action → Bool
  | [] => false
  | .invoke (.fulfilled (.scalar .undef))::rest => rest.all fun a =>
    match a with
    | .invoke _ => false
    | _ => true
  | .invoke _::_ => false
  | _::rest => resolvesOnce rest

def laterBody (s : Scope) (params : Roles) : Reader Body := fun ts => do
  let ts ← take [.word "new",.word "Promise",.lp] ts
  let ((["resolve"],form),ts) ← closure ts | none
  let (executor,ts) ← script s ⟨true,false⟩ form ts
  guard (resolvesOnce executor)
  let ts ← take [.rp,.dot,.word "then",.lp] ts
  let (([],form),ts) ← closure ts | none
  let (callback,ts) ← script s params form ts
  return (.later executor callback,← take [.rp,.semi,.rc] ts)

def readBody (s : Scope) (params : Roles) : Reader Body := fun ts => do
  if let some rest := take [.word "return"] ts then
    return ← laterBody s params (← noBreak rest)
  if (take [.word "new"] ts).isSome then return ← laterBody s params ts
  let (ops,ts) ← statements s params 13 ts
  if let some rest := take [.word "throw"] ts then
    let (v,rest) ← value s (← noBreak rest)
    return (.now ops (some v),← take [.semi,.rc] rest)
  return (.now ops none,← take [.rc] ts)

def property (s : Scope) : Reader Property := fun ts => do
  let ts ← take [.lc] ts
  if let some rest := take [.rc] ts then return (.missing,rest)
  let ts ← take [.word "then"] ts
  let ts ← take [.colon,.word "function",.lp] ts <|> take [.lp] ts
  let (params,ts) ← arguments ts
  let (body,ts) ← readBody s params (← take [.lc] ts)
  return (.method body,← take [.rc] ts)

def poison (s : Scope) : Reader Property := fun ts => do
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc,.comma,
    AsyncPromiseIter.asciiKey "then",.comma,.lc,.word "get",.colon,.word "function",
    .lp,.rp,.lc,.word "throw"] ts
  let (x,ts) ← word (← noBreak ts)
  guard (s.find x).isSome
  return (.poison x,← take [.semi,.rc,.rc,.rp] ts)

end JsProof.Test262.AsyncThenable
