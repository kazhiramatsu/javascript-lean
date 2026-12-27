import Test262FunctionMetadataRead

/-!
Ordinary object definitions and base classes. A constructor, when present,
occurs first. Other constructor spellings and the special __proto__
initializer are excluded. Computed labels must resolve to fresh Symbols.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

namespace Read
open Classes.Restricted.Read (take word eat)

def elements (inClass : Bool) : Nat → Reader (List Member)
  | _,⟨.regular .rc,_⟩::ts => some ([],ts)
  | 0,_ => none
  | fuel+1,ts => do
    let mark := if inClass then eat (.word "static") ts else none
    let (item,rest) ← method inClass (mark.getD ts)
    if let .text s := item.label then
      guard (s != ascii "__proto__")
      if inClass then guard (s != ascii "constructor")
      if mark.isSome then guard (s != ascii "prototype")
    let item := {item with isStatic := mark.isSome}
    if let some tail := eat .rc rest then return ([item],tail)
    let next ← if inClass then some rest else eat .comma rest
    let (items,tail) ← elements inClass fuel next
    return (item::items,tail)

def classValue (ts : Tokens) : Option (Creation × Tokens) := do
  let ts ← eat (.word "class") ts
  let explicit := name ts
  let ts ← eat .lc ((explicit.map Prod.snd).getD ts)
  let (ps,ts) ← if let some rest := eat (.word "constructor") ts then do
    let (ps,tail) ← params rest
    pure (ps,← take [.lc,.rc] tail)
  else some ([],ts)
  let (items,tail) ← elements true 18 ts
  return (.classObject (explicit.map Prod.fst) ps items,tail)

def creation (ts : Tokens) : Option (Creation × Tokens) := do
  if let some tail := take [.word "Symbol",.lp] ts then
    let desc := quoted tail
    let rest ← eat .rp ((desc.map Prod.snd).getD tail)
    return (.symbol (desc.map Prod.fst),rest)
  if let some rest := eat .lc ts then
    let (items,tail) ← elements false 18 rest
    return (.object items,tail)
  if let some cls := classValue ts then return cls
  let (fn,tail) ← callable ts
  return (.function fn,tail)

def base (ts : Tokens) : Option (Base × Tokens) := do
  if let some (item,tail) := creation ts then return (.fresh item,tail)
  let (x,tail) ← name ts
  return (.reference x,tail)

def trail : Nat → Reader (List Label)
  | 0,_ => none
  | n+1,⟨.regular .dot,_⟩::ts => do
    let (x,rest) ← word ts
    let (keys,tail) ← trail n rest
    return (.text (ascii x)::keys,tail)
  | n+1,⟨.regular .lb,_⟩::ts => do
    let (x,rest) ← name ts
    let (keys,tail) ← trail n (← eat .rb rest)
    return (.computed x::keys,tail)
  | _+1,ts => some ([],ts)

def path (ts : Tokens) : Option (Path × Tokens) := do
  let (first,tail) ← base ts
  let (keys,rest) ← trail 7 tail
  -- An unparenthesized ArrowFunction is not a MemberExpression.
  if let .fresh (.function f) := first then guard (f.kind != .arrow || keys.isEmpty)
  return (⟨first,keys⟩,rest)

def expression (ts : Tokens) : Option (Expression × Tokens) := do
  if let some rest := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ts then
    let (target,rest) ← path rest
    let (k,rest) ← descriptorKey (← eat .comma rest)
    let (kind,rest) ← word (← take [.rp,.dot] rest)
    if kind == "get" then return (.accessor target k .getter,rest)
    guard (kind == "set")
    return (.accessor target k .setter,rest)
  let (p,rest) ← path ts
  return (.path p,rest)

end Read
end JsProof.Test262.FunctionMetadata
