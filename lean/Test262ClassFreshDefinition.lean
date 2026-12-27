import Test262ClassFreshRead

/-!
A nested class may be defined in an instance field or returned by a
method. A private identifier in it may denote the outer declaration,
regardless of whether the child extends the outer class. References are
validated in all methods, including ones never invoked.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

namespace Read

def innerBody (outer key : String) (ts : Tokens) : Option (Inner × Tokens) := do
  if let some xs := take [.assign,.word "class"] ts then
    let (items,rest) ← plain none xs
    return (⟨key,false,false,false,items⟩,← terminate rest)
  let xs ← take [.lp,.rp,.lc] ts
  let (captured,xs) ←
    if let some rest := eat (.word "var") xs then do
      let (x,rest) ← param rest
      guard (x != outer)
      pure (some x,← take [.assign,.word "this",.semi] rest)
    else some (none,xs)
  let xs ← eat (.word "class") (← noLine (← eat (.word "return") xs))
  let xs ←
    if let some (name,rest) := variableName xs then do
      guard (name != outer && captured != some name)
      pure rest
    else some xs
  let parent := take [.word "extends",.word outer] xs
  let (items,rest) ← plain captured (parent.getD xs)
  return (⟨key,true,captured.isSome,parent.isSome,items⟩,← eat .rc (← terminate rest))

def members (outer : String) (child : Option Inner) (rev : List Item) :
    Nat → Read Shape
  | _, ⟨.rc,_⟩::rest => some (⟨rev.reverse,child⟩,rest)
  | 0, _ => none
  | n+1, ⟨.semi,_⟩::rest => members outer child rev n rest
  | n+1, ts => do
    if let some (i,rest) := item none ts then
      return ← members outer child (i::rev) n rest
    guard child.isNone
    let (key,tail) ← publicName ts
    let (d,rest) ← innerBody outer key tail
    let rev := if d.factory then ⟨key,false,false,.method,0,.nested⟩::rev else rev
    members outer (some d) rev n rest

def definition (ts : Tokens) : Option (Definition × Tokens) := do
  let (name,expr,ts) ←
    if let some xs := eat (.word "var") ts then do
      let (x,xs) ← variableName xs
      pure (x,true,← take [.assign,.word "class"] xs)
    else do
      let (x,xs) ← variableName (← eat (.word "class") ts)
      pure (x,false,xs)
  let (parent,ts) ←
    if let some rest := eat (.word "extends") ts then do
      let (x,rest) ← variableName rest
      guard (x != name)
      pure (some x,rest)
    else some (none,ts)
  let (shape,rest) ← members name none [] (ts.length+1) (← eat .lc ts)
  guard shape.valid
  return (⟨name,parent,shape⟩,← if expr then terminate rest else some rest)

def instantiate (name : String) (ts : Tokens) : Option Tokens := do
  let init := [.word "new",.word name,.lp,.rp]
  if let some xs := eat (.word "let") ts then
    let (x,tail) ← param xs
    guard (x != name)
    let tail ← terminate (← take (.assign::init) tail)
    return ← terminate (← eat (.word x) (← noLine (← eat (.word "return") tail)))
  terminate (← take init (← noLine (← eat (.word "return") ts)))

def factory (ts : Tokens) : Option (Factory × Tokens) := do
  if let some xs := eat (.word "function") ts then
    let (x,xs) ← param xs
    let tail ← noLine (← take [.lp,.rp,.lc,.word "return"] xs)
    let (items,rest) ← plain none (← eat (.word "class") tail)
    guard (validLevel [] items)
    return (⟨x,false,items⟩,← eat .rc (← terminate rest))
  let (x,xs) ← param (← eat (.word "let") ts)
  let (cls,tail) ← variableName (← take [.assign,.word "function",.lp,.rp,.lc,.word "class"] xs)
  let (items,rest) ← plain none tail
  guard (x != cls && validLevel [] items)
  let rest ← instantiate cls rest
  return (⟨x,true,items⟩,← terminate (← eat .rc rest))

end Read
end JsProof.Test262.Classes.Fresh
