import Test262ProxyEffectsSyntax

/-!
Parse explicit and omitted descriptor attributes, named data targets, and
dense result arrays. The single supported symbol binding retains its identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name Reader)
open ProxyOrigin.Read (stringKey literal sameLine putField params formal init reserve varTarget member distinct)

def accessor (getter : Bool) (t : Tokens) : Option (Option Nat × Tokens) := do
  if let some tail := take [.word "undefined"] t then return (none,tail)
  let t ← take [.word "function",.lp] t
  if getter then
    let t ← take [.rp,.lc,.word "return"] t
    sameLine t
    let (_,t) ← literal t
    return (some 1,← take [.semi,.rc] t)
  let (x,t) ← name t
  let t ← take [.rp,.lc,.word "return"] t
  sameLine t
  return (some 2,← take [.word x,.semi,.rc] t)

def assign (d : Fields) (x : String) (t : Tokens) : Option (Fields × Tokens) := do
  if x == "get" then
    guard d.getter.isNone
    let (g,t) ← accessor true t
    return ({d with getter := some g},t)
  if x == "set" then
    guard d.setter.isNone
    let (s,t) ← accessor false t
    return ({d with setter := some s},t)
  let (v,t) ← literal t
  return (← putField d x v,t)

def fields : Nat → Fields → Reader Fields
  | 0,_,_ => none
  | n+1,d,t => do
    if let some tail := take [.rc] t then return (d,tail)
    let (x,t) ← word t
    let (d,t) ← assign d x (← take [.colon] t)
    guard d.valid
    if let some tail := take [.rc] t then return (d,tail)
    fields n d (← take [.comma] t)

def descriptor (t : Tokens) : Option (Fields × Tokens) := do
  fields 7 {} (← take [.lc] t)

def series : Nat → List Change → List String → Reader (List Change)
  | 0,_,_,_ => none
  | n+1,prior,names,t => do
    if let some tail := take [.rc,.rp,.semi] t then return (prior,tail)
    let (x,t) ← word t
    guard (x != "__proto__" && !(names.contains x))
    let (d,t) ← descriptor (← take [.colon] t)
    let next := prior ++ [ProxyOrigin.Change.define (key x) d]
    if let some tail := take [.rc,.rp,.semi] t then return (next,tail)
    series n next (x :: names) (← take [.comma] t)

def edit (x : String) (saved : Option (String × Fields)) (t : Tokens) :
    Option (List Change × Tokens) := do
  let t ← take [.word "Object",.dot] t
  if let some rest := take [.word "preventExtensions",.lp,.word x,.rp,.semi] t then
    return ([.prevent],rest)
  if let some tail := take [.word "defineProperties",.lp,.word x,.comma,.lc] t then
    return ← series 9 [] [] tail
  let (k,t) ← stringKey (← take [.word "defineProperty",.lp,.word x,.comma] t)
  let t ← take [.comma] t
  if let some (y,d) := saved then
    if let some rest := take [.word y,.rp,.semi] t then return ([.define k d],rest)
  let (d,t) ← descriptor t
  return ([.define k d],← take [.rp,.semi] t)

def keyItem (sym : Option String) (index : Nat) (t : Tokens) : Option (V × Tokens) := do
  if let some rest := take [.lb,.rb] t then return (.object index,rest)
  if let some rest := take [.lc,.rc] t then return (.object index,rest)
  if let some x := sym then
    if let some rest := take [.word x] t then return (.symbol 0,rest)
  if let some rest := take [.word "Symbol",.lp,.rp] t then return (.symbol (index+1),rest)
  literal t

def elements (sym : Option String) : Nat → List V → Reader (List V)
  | 0,_,_ => none
  | n+1,xs,t => do
    if let some tail := take [.rb] t then return (xs,tail)
    let (v,t) ← keyItem sym xs.length t
    let ys := xs ++ [v]
    if let some tail := take [.rb] t then return (ys,tail)
    elements sym n ys (← take [.comma] t)

def formalAt (xs : List String) (i : Nat) (ts : Tokens) : Option Tokens := do
  let (x,t) ← name ts
  guard (formal xs x == some i)
  return t

def register (ts : Tokens) : Option (Register × Tokens) := do
  if let some (x,rest) := reserve ts then return (.flag x,rest)
  let (x,t) ← init ts
  if let some tail := take [.number 0,.semi] t then return (.counter x,tail)
  return (.symbol x,← take [.word "Symbol",.lp,.rp,.semi] t)

def visible (xs : List String) (r : Register) : Option String :=
  match r.binding with
  | none => none
  | some x => if xs.contains x then none else some x

end Read
end JsProof.Test262.ProxyEffects
