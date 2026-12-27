import Test262PromiseFlowReadCore

/-!
The program may stop in the done or value accessor, during resolver or then invocation, or after exhaustion in a throwing capability resolver. The unbound err reference is limited to the exact declaration-free source environment and a fresh realm without that name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow.Read
open PromiseMethod (take)

structure Prepare where
  name : String
  stage : Stage
  counter : String := "returnCount"
  next : Bool := false

def savedGetter (owner name : String) (ts : Tokens) : Option Tokens := do
  let t ← getter (← define owner name ts)
  endProperty (← take [.word "error",.semi] (← raising t))

def badDone : Reader Prepare := fun ts => do
  let t ← blank "poisonedDone" (← blank "iterStepThrows" ts)
  let t ← countDecl "returnCount" t
  let t ← take [.word "var",.word "error",.eq,.word "new",.word "Test262Error",.lp,.rp,.semi] t
  let t ← savedGetter "poisonedDone" "done" t
  let t ← getter (← define "poisonedDone" "value" t)
  let (kind,t) ←
    if let some rest := poison t then pure (AsyncPromiseIter.Guarded.throwFresh,rest)
    else pure (.empty,t)
  return ({name := "iterStepThrows",stage := .done kind},← endProperty t)

def badValue : Reader Prepare := fun ts => do
  let t ← countDecl "returnCount" (← blank "iterNextValThrows" ts)
  let next := countDecl "nextCount" t
  let t ← take [.word "var",.word "poisonedVal",.eq,.lc,.word "done",.colon,.word "false",
    .rc,.semi,.word "var",.word "error",.eq,.word "new",.word "Test262Error",.lp,.rp,
    .semi] (next.getD t)
  return ({name := "iterNextValThrows",stage := .value,next := next.isSome},
    ← savedGetter "poisonedVal" "value" t)

def badCapability : Reader Prepare := fun ts => do
  let next := countDecl "nextCount" ts
  let t ← blank "iter" (← countDecl "returnCount" (next.getD ts))
  return ({name := "iter",stage := .complete,next := next.isSome},t)

def badThen : Reader Prepare := fun ts => do
  let t ← pending "promise" ts
  let t ← (do blank "iter" (← countDecl "returnCount" t)) <|>
    (do countDecl "returnCount" (← blank "iter" t))
  return ({name := "iter",stage := .thenRead},t)

def badResolve : Reader Prepare := fun ts => do
  let ⟨.word name,_⟩ :: t ← take [.word "var"] (← blank "iterDoneSpy" ts) | none
  guard (name == "callCount" || name == "returnCount")
  let t ← take [.eq,.number 0,.semi] t
  return ({name := "iterDoneSpy",stage := .resolve .testError,counter := name},t)

def prepare (ts : Tokens) : Option (Prepare × Tokens) :=
  badDone ts <|> badValue ts <|> badCapability ts <|> badThen ts <|> badResolve ts

def stepObject (s : Stage) (t : Tokens) : Option Tokens :=
  match s with
  | .value => take [.word "poisonedVal"] t
  | .done _ => take [.word "poisonedDone"] t
  | .complete => take [.lc,.word "done",.colon,.word "true",.rc] t
  | .resolve _ =>
    take [.lc,.word "value",.colon,.word "null",.comma,.word "done",.colon,.word "false",.rc] t
  | .thenRead | .thenCall =>
    take [.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon,.word "promise",.rc] t

def iterator (p : Prepare) : Reader Cleanup := fun ts => do
  let t ← take [.word p.name,.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,
    .word "function",.lp,.rp,.lc] ts
  let t ← form (← take [.lc,.word "next"] (← ret t))
  let t ← if p.next then increment "nextCount" t else some t
  let t ← stepObject p.stage (← ret t)
  let t ← form (← take [.semi,.rc,.comma,.word "return"] t)
  let t ← increment p.counter t
  let ready ← key p.counter
  let explicit := do take [.lc,.rc,.semi] (← ret t)
  let t ← take [.rc,.rc,.semi,.rc,.semi] (explicit.getD t)
  return (.log ready explicit.isSome,t)

def resolveFault : Reader Cause := fun ts => do
  let t ← take [.word "Promise",.dot,.word "resolve",.eq,.word "function",.lp,.rp,.lc] ts
  let t ← raising t
  if let some tail := take [.word "err",.semi,.rc,.semi] t then
    guard (Realm.available "err")
    return (.reference,tail)
  let (why,t) ← freshError t
  return (why,← take [.rc,.semi] t)

def thenFault : Reader Stage := fun ts => do
  if let some t := take [.word "promise",.dot,.word "then",.eq,.word "function",.lp,.rp,.lc] ts then
    return (.thenCall,← take [.rc,.semi] (← poison t))
  let t ← define "promise" "then" ts
  if let some tail := getter t then
    return (.thenRead,← endProperty (← poison tail))
  let t ← take [.word "value",.colon,.word "function",.lp,.rp,.lc] t
  return (.thenCall,← endProperty (← poison t))

def capabilityFault (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "P",.eq,.word "function",.lp,.word "executor",.rp,.lc] ts
  let t ← take [.word "new",.word "Promise",.lp,.word "function",.lp,.word "_",.comma,
    .word "reject",.rp,.lc,.word "executor",.lp,.word "function",.lp,.rp,.lc] (← ret t)
  let t ← take [.rc,.comma,.word "reject",.rp,.semi,.rc,.rp,.semi,.rc,.semi,
    .word "P",.dot,.word "resolve",.eq] (← poison t)
  if let some tail := take [.word "Promise",.dot,.word "resolve",.semi] t then return tail
  let t ← take [.word "function",.lp,.rp,.lc] t
  take [.rc,.semi] (← poison t)

def stopped (ts : Tokens) : Option File := do
  let (p,t) ← prepare ts
  let (cleanup,t) ← iterator p t
  let (stage,owner,t) ← match p.stage with
    | .resolve _ => do
      let (why,rest) ← resolveFault t
      pure (Stage.resolve why,none,rest)
    | .thenRead => do
      let (stage,rest) ← thenFault t
      pure (stage,none,rest)
    | .complete => do pure (.complete,some "P",← capabilityFault t)
    | other => pure (other,none,t)
  let (op,t) ← method owner t
  if let .complete := stage then guard (op == .all || op == .allSettled)
  let c ← key p.counter
  let fields := if p.next then [c,Counter.next] else [c]
  finish op (.stopped ⟨stage,p.next,cleanup⟩) fields (← take [.word p.name] t)

end JsProof.Test262.PromiseFlow.Read
