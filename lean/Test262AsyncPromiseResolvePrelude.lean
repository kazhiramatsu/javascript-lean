import Test262AsyncPromiseResolveLex

/-!
The prefix permits no arbitrary statement. Each initializer sees earlier names and no resolver parameter as a global. The operator grammar after a declaration is closed, and both species and then replacement have a single writable receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod (Scope Statement Call take)

-- Closed, immutable argument expressions. Closure bodies may refer only
-- to previously declared, ordinary value cells, never saved resolvers.
def argumentExpr : PromiseMethod.Expr → Bool
  | .literal _ | .newObject => true
  | .read x => ["thenable","thenableWithError","value","nonThenable","poisonedThen",
      "p","promise"].contains x
  | _ => false

def plainCall : Call → Bool
  | .invoke _ arg => argumentExpr arg
  | .raise .errorObject | .raise .testError => true
  | .raise arg => argumentExpr arg
  | _ => false

def allowedInit : Statement → Bool
  | .init "returnValue" (.literal .null)
  | .init "value" .newObject
  | .init "nonThenable" .newObject
  | .poison "poisonedThen" (.read "value") => true
  | .init "lateCallCount" (.literal (.number n)) => decide (n = Values.Number.ofNat 0)
  | .chain (.immediate false (.literal .undef)) [] (some "thenable") => true
  | .chain (.construct code) [] (some "thenable") => code.all plainCall
  | .thenable "thenable" code | .thenable "thenableWithError" code => code.all plainCall
  | _ => false

def declaration (s : Scope) : Reader (Scope × List Statement) := fun ts => do
  let (x,ts) ← PromiseMethod.variableId ts
  guard (!s.globals.contains x)
  let scope := {s with globals := x :: s.globals}
  if x == "resolve" || x == "reject" then
    if let some rest := take [.comma] ts then
      let (y,ts) ← PromiseMethod.variableId rest
      guard (x != y && (y == "resolve" || y == "reject") && !s.globals.contains y)
      return (({scope with globals := y :: scope.globals},[.reserve x,.reserve y]),
        ← take [.semi] ts)
    return ((scope,[.reserve x]),← take [.semi] ts)
  let (op,ts) ← PromiseMethod.initializer s x (← take [.eq] ts)
  guard (allowedInit op)
  return ((scope,[.reserve x,op]),← take [.semi] ts)

def declarations : Nat → Scope → Reader (Scope × List Statement)
  | 0,_,_ => none
  | n+1,s,ts@(⟨.word "var",_⟩ :: rest@(⟨.word x,_⟩ :: _)) => do
    if x == "p" || x == "promise" then return ((s,[]),ts)
    let ((scope,code),tail) ← declaration s rest
    let ((final,more),last) ← declarations n scope tail
    return ((final,code ++ more),last)
  | _+1,s,ts => some ((s,[]),ts)

def readSpecies (s : Scope) (ts : Tokens) : Option Tokens := do
  guard (s.free "thenable" && s.free "value")
  let rest ← take [.word "thenable",.dot,.word "constructor",.eq,.lc,.rc,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "thenable",.dot,.word "constructor",
    .comma,.word "Symbol",.dot,.word "species",.comma,.lc,.word "get",.colon,
    .word "function",.lp,.rp,.lc,.word "throw"] ts
  guard (PromiseMethod.sameLine rest)
  take [.word "value",.semi,.rc,.rc,.rp,.semi] rest

def custom (s : Scope) : Reader (List Call) := fun ts => do
  guard (s.free "thenable")
  let (code,rest) ← PromiseMethod.executor s (← take [.word "thenable",.dot,
    .word "then",.eq] ts)
  guard (!code.isEmpty && code.all plainCall)
  return (code,← take [.semi] rest)

def late (s : Scope) (ts : Tokens) : Option Tokens := do
  guard (s.free "thenable" && s.free "lateCallCount")
  take [.word "thenable",.dot,.word "then",.eq,.word "function",.lp,.rp,.lc,
    .word "lateCallCount",.addEq,.number 1,.semi,.rc,.semi] ts

def named (s : Scope) : Reader Entry := fun ts => do
  let (params,tail) ← PromiseMethod.formals (← take [.word "function",.word "executor",.lp] ts)
  guard (params.length == 2)
  let (code,rest) ← PromiseMethod.block (PromiseMethod.readCall {s with blocked := params})
    (tail.length+1) (← take [.lc] tail)
  guard (!code.isEmpty && code.all plainCall)
  let last ← take [.word "new",.word "Promise",.lp,.word "executor",.rp,.dot,.word "then",.lp,
    .word "$DONE",.comma,.word "$DONE",.rp,.semi] rest
  return (.named code,last)

end JsProof.Test262.AsyncPromiseResolve
