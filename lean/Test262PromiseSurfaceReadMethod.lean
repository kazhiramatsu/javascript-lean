import Test262PromiseSurfaceReadCore

/-!
Trim unary and relational operators only at their actual precedence.
A bare harness assert requires a Boolean true. Both it and its double
negation form are limited to the Boolean result of instanceof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface.Read
open PromiseMethod (take message)

def intrinsic (ts : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.word "Promise",.dot,.word "prototype"] ts then
    if let some t := take [.dot,.word "constructor"] t then return (.protoCtor,t)
    if let some t := take [.lb,.word "Symbol",.dot,.word "toStringTag",.rb] t then return (.toStringTag,t)
    if let some (m,t) := (take [.dot] t).bind method then return (.method false m,t)
    return (.proto,t)
  if let some t := take [.word "Promise",.lb,.word "Symbol",.dot,.word "species",.rb] ts then
    return (.species,t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "Promise",
      .dot,.word "prototype",.rp] ts then return (.parent,t)
  if let some t := take [.word "Object",.dot,.word "prototype"] ts then return (.objectPrototype,t)
  return (.ctor,← take [.word "Promise"] ts)

def localValue (scope : Scope) (ts : Tokens) : Option (Expr × Tokens) := do
  match scope with
  | .global => none
  | .instance =>
    let (m,t) ← method (← take [.word "p",.dot] ts)
    return (.method true m,t)
  | .record => return (.instance,← take [.word "instance"] ts)
  | .descriptor x =>
    let t ← take [.word x,.dot] ts
    if let some rest := take [.word "get"] t then return (.fromDesc false,rest)
    return (.fromDesc true,← take [.word "set"] t)

def value (scope : Scope) (ts : Tokens) : Option (Expr × Tokens) := do
  let (x,t) ← intrinsic ts <|> localValue scope ts
  if let some more := take [.dot,.word "length"] t then return (.arity x,more)
  if let some more := take [.dot,.word "name"] t then return (.name x,more)
  return (x,t)

def instanceOf (scope : Scope) (ts : Tokens) : Option (Expr × Tokens) := do
  let (x,t) ← value scope ts
  let t ← take [.word "instanceof"] t
  if let some more := take [.word "Function"] t then return (.function x,more)
  return (.inherits x,← take [.word "Object"] t)

def term (scope : Scope) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (.primitive v,t) := ProxyOrigin.Read.literal ts then return (.literal v,t)
  if let some t := take [.word "typeof"] ts then
    let (x,t) ← value scope t
    return (.kind x,t)
  instanceOf scope ts <|> value scope ts

def assertion (scope : Scope) (ts : Tokens) : Option (Check × Tokens) := do
  let t ← take [.word "assert"] ts
  if let some t := take [.lp] t then
    if let some t := take [.bang,.bang,.lp] t then
      let (x,t) ← instanceOf scope t
      return (.same x (.literal (.flag true)),← message (← take [.rp] t))
    let (x,t) ← instanceOf scope t
    return (.same x (.literal (.flag true)),← message t)
  let ⟨.word op,_⟩ :: t ← take [.dot] t | none
  guard (op == "sameValue" || op == "notSameValue")
  let (x,t) ← term scope (← take [.lp] t)
  if let .literal _ := x then none
  let (y,t) ← term scope (← take [.comma] t)
  return ((if op == "sameValue" then Check.same else Check.different) x y,← message t)

def assertions (scope : Scope) : Nat → Reader (List Check)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    if let some (a,t) := assertion scope ts then
      let (rest,t) ← assertions scope n t
      return (a :: rest,t)
    return ([],ts)

end JsProof.Test262.PromiseSurface.Read
