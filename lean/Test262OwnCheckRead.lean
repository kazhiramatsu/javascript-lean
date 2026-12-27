import Test262OwnCheckTerms

/-!
Only explicit own-property calls and checked introspection on pristine methods.
Every statement consumes its semicolon. Unsupported expressions leave no successful prefix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine literal stringKey)
open ProxyCall.Read (name init assertionEnd)

def protoMethod : Reader API
  | ⟨.word "hasOwnProperty",_⟩::ts => some (.hasOwnProperty,ts)
  | ⟨.word "propertyIsEnumerable",_⟩::ts => some (.propertyIsEnumerable,ts)
  | _ => none

def intrinsic (t : Tokens) : Option (API × Tokens) := do
  let t ← take [.word "Object",.dot] t
  if let some t := take [.word "hasOwn"] t then return (.hasOwn,t)
  protoMethod (← take [.word "prototype",.dot] t)

def receiver (ts : Tokens) : Option (Target × Tokens) := do
  if let some t := take [.word "null"] ts then return (.nullish true,t)
  if let some t := take [.word "undefined"] ts then return (.nullish false,t)
  if let some (api,t) := intrinsic ts then return (.method api,t)
  if let some t := take [.word "Object",.dot,.word "prototype"] ts then return (.objectProto,t)
  if let some t := take [.word "Object"] ts then return (.objectCtor,t)
  let (x,t) ← name ts
  return (.variable x,t)

def member (ts : Tokens) : Option ((Target × API) × Tokens) := do
  if let some (api,t) := intrinsic ts then
    if !(take [.dot] t).isSome then
      let base := if api = .hasOwn then Target.objectCtor else .objectProto
      return ((base,api),t)
  let (base,t) ← receiver ts
  let (api,t) ← protoMethod (← take [.dot] t)
  return ((base,api),t)

def query (ts : Tokens) : Option (Query × Tokens) := do
  if let some (api,t) := intrinsic ts then
    let borrowed := take [.dot,.word "call",.lp] t
    if api = .hasOwn || borrowed.isSome then
      let (site,t) ← if api = .hasOwn then do
          pure (Site.staticCall,← take [.lp] t)
        else do pure (Site.borrowed,← borrowed)
      let (base,t) ← receiver t
      let (arg,t) ← atom (← take [.comma] t)
      return (⟨api,site,base,arg⟩,← take [.rp] t)
  let ((base,api),t) ← member ts
  guard (api != .hasOwn)
  let (arg,t) ← atom (← take [.lp] t)
  return (⟨api,.direct,base,arg⟩,← take [.rp] t)

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.word "typeof"] ts then
    let ((base,api),t) ← member t
    return (.methodType base api,t)
  if let some t := take [.bang] ts then
    if let some t := take [.bang] t then
      let (q,t) ← query t
      return (.question q 2,t)
    let (q,t) ← query t
    return (.question q 1,t)
  if let some (q,t) := query ts then return (.question q 0,t)
  if let some (api,t) := intrinsic ts then
    let (k,t) ← word (← take [.dot] t)
    guard (k == "length" || k == "prototype")
    return (.property api (key k),t)
  let (x,t) ← name ts
  if let some t := take [.dot] t then
    let (k,t) ← word t
    return (.field x (key k),t)
  return (.ref x,t)

def assertion (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.word "assert"] t
  if let some t := take [.lp] t then
    let (a,t) ← term t
    return (.truth a,← assertionEnd t)
  if let some t := take [.dot,.word "sameValue",.lp] t then
    let (a,t) ← term t
    let (v,t) ← literal (← take [.comma] t)
    return (.same a v,← assertionEnd t)
  let (e,t) ← word (← take [.dot,.word "throws",.lp] t)
  guard (e == "TypeError" || e == "Test262Error")
  let (q,t) ← query (← take [.comma,.word "function",.lp,.rp,.lc] t)
  return (.throws (e == "Test262Error") q,← assertionEnd (← take [.semi,.rc] t))

def command : Reader Command
  | t@(⟨.word "var",_⟩::_) => declaration t
  | t@(⟨.word "Object",_⟩::_) => define t
  | t@(⟨.word "assert",_⟩::_) => assertion t
  | t => writeSymbol t

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,tail) ← command t
    return c::(← commands n tail)
end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands ts.length ts⟩
end JsProof.Test262.OwnCheck
