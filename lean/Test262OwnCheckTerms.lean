import Test262OwnCheckSyntax

/-!
Parse closure bodies with one optional write and one exit. Restricted productions
and postfix increment use the line flags retained through block comments.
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

def atom (t : Tokens) : Option (Atom × Tokens) := do
  if let some (v,t) := literal t then return (.literal v,t)
  let (x,t) ← name t
  return (.ref x,t)

def effect (t : Tokens) : Option (Effect × Tokens) := do
  if let some t := take [.word "this",.dot] t then
    let (x,t) ← word t
    guard (x != "__proto__")
    let (v,t) ← atom (← take [.eq] t)
    return (.remember (key x) v,← take [.semi] t)
  if let some (x,t) := name t then
    if let some t := take [.addEq,.number 1,.semi] t then return (.increment x,t)
    sameLine t
    return (.increment x,← take [.increment,.semi] t)
  return (.none,t)

def close (t : Tokens) : Option Tokens :=
  take [.rc] t <|> take [.semi,.rc] t

def exit (t : Tokens) : Option (Exit × Tokens) := do
  if let some t := close t then return (.returns (.literal .undef),t)
  if let some t := take [.word "return"] t then
    sameLine t
    let (v,t) ← atom t
    return (.returns v,← close t)
  let t ← take [.word "throw"] t
  sameLine t
  let t ← take [.word "new",.word "Test262Error",.lp] t
  let t := match t with | ⟨.str _,_⟩::ts => ts | _ => t
  return (.raises,← close (← take [.rp] t))

def closure (t : Tokens) : Option (Closure × Tokens) := do
  let t ← take [.lp] t
  let (param,t) := match name t with
    | some (x,rest) => (some x,rest)
    | none => (none,t)
  let (e,t) ← effect (← take [.rp,.lc] t)
  let (last,t) ← exit t
  return (⟨param,e,last⟩,t)

def value (t : Tokens) : Option (Init × Tokens) := do
  if let some (v,t) := literal t then return (.value v,t)
  let (f,t) ← closure (← take [.word "function"] t)
  return (.function f,t)

def element (t : Tokens) : Option (Element × Tokens) := do
  let (x,t) ← word t
  if let some t := take [.colon] t then
    guard (x != "__proto__")
    let (v,t) ← value t
    return (.field (key x) v,t)
  let (field,t) ← word t
  let (fn,t) ← closure t
  if x == "get" && fn.formal.isNone then return (.getter (key field) fn,t)
  guard (x == "set" && fn.formal.isSome)
  return (.setter (key field) fn,t)

def descriptorEntry (t : Tokens) : Option ((String × Init) × Tokens) := do
  let (x,t) ← word t
  guard (["value","writable","enumerable","configurable","get","set"].contains x)
  let (v,t) ← value (← take [.colon] t)
  return ((x,v),t)

def sequence (item : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (v,t) ← item t
    if let some t := take [.rc] t then return ([v],t)
    let (more,t) ← sequence item n (← take [.comma] t)
    return (v::more,t)

def initial (ts : Tokens) : Option (Intro × Tokens) := do
  if let some (v,t) := literal ts then return (.value v,t)
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol,t)
  if let some t := take [.lc] ts then
    let (ps,t) ← sequence element t.length t
    return (.record ps,t)
  let (base,t) ← name (← take [.word "Object",.dot,.word "create",.lp] ts)
  return (.child base,← take [.rp] t)

def declaration (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← init t
  let (v,t) ← initial t
  return (.declare x v,← take [.semi] t)

def define (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp] t
  let (x,t) ← name t
  let (k,t) ← stringKey (← take [.comma] t)
  let (attrs,t) ← sequence descriptorEntry 7 (← take [.comma,.lc] t)
  return (.define x k attrs,← take [.rp,.semi] t)

def symbol (ts : Tokens) : Option (Option String × Tokens) := do
  if let some t := take [.word "Symbol",.dot,.word "toPrimitive"] ts then
    return (none,t)
  let (x,t) ← name ts
  return (some x,t)

def writeSymbol (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← name t
  let (tag,t) ← symbol (← take [.lb] t)
  let (v,t) ← value (← take [.rb,.eq] t)
  return (.writeSymbol x tag v,← take [.semi] t)
end Read
end JsProof.Test262.OwnCheck
