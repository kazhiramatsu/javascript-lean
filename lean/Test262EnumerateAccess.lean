import Test262EnumerateTerms

/-!
Descriptors are closed data literals. The getter may change an object's
contents before the next property query. Empty setters ignore their argument.
Path observations use only explicit nonnegative array indices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (Reader take name word)

def bit : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def field (p : Patch) (t : Tokens) : Option (Patch × Tokens) := do
  let (k,t) ← property t
  let t ← take [.colon] t
  if k = key "get" then
    guard p.getter.isNone
    let (g,t) ← getter (← take [.word "function"] t)
    return ({p with getter := some g},t)
  if k = key "set" then
    guard (!p.setter)
    let t ← take [.word "function",.lp] t
    let (_,t) ← name t
    return ({p with setter := true},← take [.rp,.lc,.rc] t)
  if k = key "value" then
    guard p.value.isNone
    let (a,t) ← atom t
    return ({p with value := some a},t)
  let (b,t) ← bit t
  if k = key "writable" then
    guard p.writable.isNone
    return ({p with writable := some b},t)
  if k = key "enumerable" then
    guard p.enumerable.isNone
    return ({p with enumerable := some b},t)
  guard (k = key "configurable" && p.configurable.isNone)
  return ({p with configurable := some b},t)

def fields : Nat → Patch → Reader Patch
  | 0,_,_ => none
  | fuel+1,p,t => do
    if let some t := take [.rc] t then return (p,t)
    let (p,t) ← field p t
    if let some t := take [.rc] t then return (p,t)
    fields fuel p (← take [.comma] t)

def define (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp] t
  let (x,t) ← name t
  let (k,t) ← label (← take [.comma] t)
  let (patch,t) ← fields 7 {} (← take [.comma,.lc] t)
  let t ← take [.rp] t
  if let some t := take [.semi] t then return (.define x k patch,t)
  let ⟨.word next,true⟩::_ := t | none
  guard (next != "in" && next != "instanceof")
  return (.define x k patch,t)

def indices : Tokens → List Nat × Tokens
  | ⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::t =>
    let (xs,t) := indices t
    (n::xs,t)
  | t => ([],t)

def path (t : Tokens) : Option (Path × Tokens) := do
  let (x,t) ← name t
  let (ns,t) := indices t
  return (⟨x,ns⟩,t)

def view (t : Tokens) : Option (View × Tokens) := do
  if let some t := take [.word "Array",.dot,.word "isArray",.lp] t then
    let (p,t) ← path t
    return (.isArray p,← take [.rp] t)
  if let some t := take [.word "Object",.dot] t then
    let (method,t) ← word t
    let (p,t) ← path (← take [.lp] t)
    let t ← take [.rp] t
    match method with
    | "isExtensible" => return (.extensible p,t)
    | "isSealed" => return (.integrity p false,t)
    | "isFrozen" => return (.integrity p true,t)
    | _ => none
  let (p,t) ← path t
  if let some t := take [.word "instanceof",.word "Array"] t then return (.instance p,t)
  if let some t := take [.dot,.word "length"] t then return (.length p,t)
  if let some t := take [.dot,.word "hasOwnProperty",.lp] t then
    let (.plain k,t) ← label t | none
    return (.own p k,← take [.rp] t)
  return (.read p,t)

def method : Reader API
  | ⟨.word "Reflect",_⟩::⟨.dot,_⟩::⟨.word "ownKeys",_⟩::t => some (.reflect,t)
  | ⟨.word "Object",_⟩::⟨.dot,_⟩::⟨.word x,_⟩::t =>
    match x with
    | "getOwnPropertyNames" => some (.names,t)
    | "getOwnPropertySymbols" => some (.symbols,t)
    | "keys" => some (.enumerable .keys,t)
    | "entries" => some (.enumerable .entries,t)
    | "values" => some (.enumerable .values,t)
    | _ => none
  | _ => none

def query (t : Tokens) : Option (Query × Tokens) := do
  let (m,t) ← method t
  let (value,t) ← input (← take [.lp] t)
  return (⟨m,value⟩,← take [.rp] t)
end Read
end JsProof.Test262.Enumerate
