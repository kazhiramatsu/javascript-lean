import Test262ModuleThenSyntax

/-!
The Script-only setup may have a var and a function with the same
name. An object specifier must return its own string through ToString.
A computed access to then must be the identity callback. A generator
request must extract the value from its iterator result object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

namespace Read

open ModuleAsync.Read (take name sameLine)
open ModuleLive.Parse (literal)

structure Prefix where
  binding : Option String := none
  conversion : Option String := none
  deriving Repr

def before (goal : Goal) : Reader Prefix
  | ⟨.word "var",_⟩ :: ts => do
    let .script _ := goal | none
    let (x,t) ← name ts
    let t ← take [.semi,.word "function",.word x,.lp,.rp,.lc,.rc] t
    return (⟨some x,none⟩,t)
  | ⟨.word "const",_⟩ :: ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (Realm.available x)
    let ⟨.str v,false⟩ :: t ← take [.word "toString",.lp,.rp,.lc,.word "return"] ts | none
    let path ← Modules.Parse.ascii v
    return (⟨some x,some path⟩,← take [.semi,.rc,.rc,.semi] t)
  | ts => some ({},ts)

def fresh (pre : Prefix) (x : String) : Bool := pre.binding != some x

def specifier (pre : Prefix) (ts : Tokens) : Option (String × Tokens) := do
  let ts ← take [.word "import",.lp] ts
  let (path,ts) ← match pre.conversion,ts with
    | none, ⟨.str units,_⟩ :: ⟨.rp,_⟩ :: t => do pure (← Modules.Parse.ascii units,t)
    | some path, ⟨.word x,_⟩ :: ⟨.rp,_⟩ :: t => do
      guard (pre.binding == some x)
      pure (path,t)
    | _,_ => none
  guard (Modules.fileFormat path == some .javascript)
  return (path,ts)

def chain (pre : Prefix) (ts : Tokens) : Option (Chain × Tokens) := do
  let (path,t) ← specifier pre ts
  if let ⟨.lb,_⟩ :: ⟨.str key,_⟩ :: t := t then
    guard ((← Modules.Parse.ascii key) == "then")
    let (x,t) ← name (← take [.rb,.lp] t)
    guard (sameLine t)
    return (⟨path,true⟩,← take [.arrow,.word x,.rp] t)
  return (⟨path,false⟩,t)

def finish := take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp]

def report (ts : Tokens) : Option Tokens := do
  take [.dot,.word "catch",.lp,.word "$DONE",.rp,.semi] (← finish ts)

def arrow (iterator : Bool) (ts : Tokens) : Option (String × Tokens) := do
  let ts ← take [.dot,.word "then",.lp] ts
  let (x,t) ← if iterator then do
    let (x,t) ← name (← take [.lp,.lc,.word "value",.colon] ts)
    pure (x,← take [.rc,.rp] t)
  else name ts
  guard (sameLine t)
  return (x,← take [.arrow,.lc] t)

end Read

end JsProof.Test262.ModuleThen
