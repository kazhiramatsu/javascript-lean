import Test262AsyncPromiseInvokeRead

/-!
Bind only the names and values introduced by these fixed setup forms.
An iterator getter which must be unreachable is still parsed in full.
The constructor wrapper must forward its executor and explicitly return
the resulting promise. Input creation precedes static method execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open AsyncPromiseIter (take quoted noBreak operation)

def nonCallable (ts : Tokens) : Option Tokens := do
  let tail ← take [.word "Promise",.dot,.word "resolve",.eq] ts
  if let some rest := take [.word "null",.semi] tail then return rest
  let (_,rest) ← quoted tail
  take [.semi] rest

def poisoned : Reader Scope := fun ts => do
  let ts ← declaration "const" "iter" ts
  let ts ← take [.lc,.word "get",.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc] ts
  let ts ← take [.rc] (← throwTest ts)
  let ts ← take [.rc,.semi] (comma ts)
  if let some tail := nonCallable ts then
    return ({dispatch := {resolve := .nonCallable},iterator := some .poisoned},tail)
  let ts ← declaration "const" "resolveError" ts
  let (_,ts) ← quoted (← take [.lc,.word "name",.colon] ts)
  let (getter,tail) ← access "Promise" "resolve" "resolveError" (← take [.rc,.semi] ts)
  guard getter
  let invoke : Invocation := {resolve := .getThrows .record}
  return ({dispatch := invoke,reference := some ("resolveError",.record),iterator := some .poisoned},tail)

def wrapper : Reader Scope := fun ts => do
  let ts ← declaration "var" "CustomPromise" (← namedError "var" "err" ts)
  let ts ← take [.word "function",.lp,.word "executor",.rp,.lc] ts
  let ts ← take [.word "new",.word "Promise",.lp,.word "executor",.rp,.semi,.rc,.semi]
      (← returnExpr ts)
  let (getter,tail) ← access "CustomPromise" "resolve" "err" ts
  guard (!getter)
  let dispatch : Invocation := {constructor := .wrapper,resolve := .callThrows .saved}
  return ({dispatch,reference := some ("err",.saved)},tail)

def poisonedPromise : Reader Scope := fun ts => do
  let ts ← newPromise (← declaration "var" "promise" ts)
  let ts ← namedError "var" "error" (← take [.semi] ts)
  let (getter,tail) ← access "promise" "then" "error" ts
  let dispatch : Invocation := {andThen := if getter then .getThrows else .callThrows}
  return ({dispatch,reference := some ("error",.saved),promise := some .pending},tail)

def saved (kind name : String) : Reader Scope := fun ts => do
  let ts ← namedError kind name ts
  let ready := take [.word "let",.word "promise",.eq,.word "Promise",.dot,
    .word "resolve",.lp,.rp,.semi] ts
  let scope : Scope := {reference := some (name,.saved),promise := ready.map fun _ => .fulfilled}
  let (s,ts) ← withIterator scope (ready.getD ts)
  if s.promise.isSome then
    let (getter,tail) ← access "promise" "then" name ts
    return ({s with dispatch := {andThen := if getter then .getThrows else .callThrows}},tail)
  let (getter,tail) ← access "Promise" "resolve" name ts
  return ({s with dispatch := {resolve := if getter then .getThrows .saved else .callThrows .saved}},tail)

def preamble : Reader Scope := fun ts => do
  if let some rest := nonCallable ts then return ({dispatch := {resolve := .nonCallable}},rest)
  if let some found := poisoned ts then return found
  if let some found := poisonedPromise ts then return found
  if let some found := wrapper ts then return found
  if let some found := saved "var" "error" ts then return found
  if let some found := saved "var" "thrown" ts then return found
  saved "let" "error" ts

def argument (s : Scope) : Reader Input := fun ts => do
  if let some iter := s.iterator then return (iter,← take [.word "iter"] ts)
  let ts ← take [.lb] ts
  if let some status := s.promise then
    return (.single (.promise status),← take [.word "promise",.rb] ts)
  if let some rest := newPromise ts then return (.single (.promise .pending),← take [.rb] rest)
  let (n,tail) ← AsyncPromiseIter.number ts
  return (.single (.number n),← take [.rb] tail)

def combinator (s : Scope) : Reader (AsyncPromiseIter.Op × Input) := fun ts => do
  let (op,ts) ← operation (← take [.word "Promise",.dot] ts)
  let ts ← match s.dispatch.constructor with
    | .native => take [.lp] ts
    | .wrapper => take [.dot,.word "call",.lp,.word "CustomPromise",.comma] ts
  let (arg,ts) ← argument s ts
  return ((op,arg),← take [.rp,.dot,.word "then",.lp] ts)

end JsProof.Test262.AsyncPromiseInvoke
