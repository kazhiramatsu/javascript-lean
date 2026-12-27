import Test262GeneratorMethodPause

/-!
The body reader uses an exhaustive, delimited statement grammar.
Nested functions with yield as an ordinary identifier never run.
They are accepted only in a sloppy environment by the mode check.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

namespace Read

def inert (ts : Tokens) : Option (Action × Tokens) := do
  if let some tail := take [.lp,.word "function",.word "yield",.lp,.rp,.lc,.rc,.rp] ts then
    return (.inert .namedFunction,← endStmt tail)
  if let some tail := take [.word "function"] ts then
    let (x,tail) ← name tail
    let tail ← take [.lp,.rp,.lc,.word "yield",.eq,.number 1] tail
    return (.inert (.inner x),← take [.rc] (← endStmt tail))
  let tail ← take [.lp,.lc] ts
  if let some tail := take [.word "yield",.colon] tail then
    let (v,tail) ← scalar tail
    return (.inert (.property v),← endStmt (← take [.rc,.rp] tail))
  let tail ← take [.word "get",.word "yield",.lp,.rp,.lc,.word "return"] tail
  guard (!returnLine tail)
  let (v,tail) ← scalar tail
  return (.inert (.getter v),← endStmt (← take [.rc,.rc,.rp] (← endStmt tail)))

def attempt (ts : Tokens) : Option (Action × Tokens) := do
  let ts ← take [.word "try",.lc] ts
  if let some rest := take [.word "throw"] ts then
    guard (!returnLine rest)
    let tail ← take [.word "new",.word "Error",.lp,.rp] rest
    let (x,tail) ← name (← take [.rc,.word "catch",.lp] (← endStmt tail))
    let tail ← take [.rp,.lc,.word "yield"] tail
    guard (!returnLine tail)
    let (v,tail) ← scalar tail
    return (.catchYield x v,← take [.rc] (← endStmt tail))
  let (p,tail) ← pause ts
  let (x,tail) ← name (← take [.rc,.word "catch",.lp] (← endStmt tail))
  let tail ← take [.rp,.lc,.word "throw"] tail
  guard (!returnLine tail)
  let tail ← take [.word x] tail
  return (.tryYield x p,← take [.rc] (← endStmt tail))

def count (ts : Tokens) : Option (Action × Tokens) := do
  let (x,ts) ← name (← take [.word "for",.lp,.word "var"] ts)
  let (n,ts) ← num (← take [.eq,.number 0,.semi,.word x,.less] ts)
  guard (n ≤ 16)
  let ⟨.increment,false⟩::ts ← take [.semi,.word x] ts | none
  let ts ← take [.rp,.lc,.word "yield"] ts
  guard (!returnLine ts)
  let ts ← take [.word x] ts
  return (.count x n,← take [.rc] (← endStmt ts))

def action (ts : Tokens) : Option (Action × Tokens) := do
  if let some result := inert ts then return result
  if let some rest := take [.lb] ts then
    let (p,rest) ← pause rest
    return (.array p,← endStmt (← take [.rb] rest))
  if let some rest := take [.lc] ts then
    let (p,rest) ← pause rest
    return (.block p,← take [.rc] (← endStmt rest))
  if let some result := count ts then return result
  if let some result := attempt ts then return result
  if let some (i,tail) := index ts then
    if let some rest := take [.eq] tail then
      let (v,tail) ← scalar rest
      return (.write i v,← endStmt tail)
  if let some (x,tail) := name ts then
    if let some rest := take [.eq] tail then
      let (p,tail) ← pause rest
      return (.store x p,← endStmt tail)
    if let some rest := take [.dot,.word "next",.lp] tail then
      let (v,tail) := (scalar rest).getD (.undef,rest)
      return (.reenter x v,← endStmt (← take [.rp] tail))
  plain ts

def actions : Nat → Reader (List Action)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (item,rest) ← action ts
    let (items,tail) ← actions n rest
    return (item::items,tail)

def names : Nat → Reader (List String)
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← name ts
    if let some rest := take [.comma] ts then
      let (xs,rest) ← names n rest
      return (x::xs,rest)
    return ([x],ts)

def distinct : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && distinct xs

def code (ts : Tokens) : Option (Code × Tokens) := do
  let ts ← take [.lp] ts
  let (params,tail) := (names 8 ts).getD ([],ts)
  guard (distinct params)
  let (body,tail) ← actions 16 (← take [.rp,.lc] tail)
  return (⟨params,body⟩,tail)
end Read
end JsProof.Test262.GeneratorMethod
