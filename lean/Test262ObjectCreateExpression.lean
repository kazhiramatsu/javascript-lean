import Test262ObjectCreateCallback

/-!
Preserve data-field order and expression precedence. Parentheses introduce
a nested expression. Object.create has a separate production whose
prototype input is either null or a fresh empty object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (literal fields literals property)
open ObjectBox.Read (assertionEnd endStatement)

def entries (read : Reader Expr) : Nat → Expr → Reader Expr
  | 0,_,_ => none
  | fuel+1,prior,t => do
    if let some t := take [.rc] t then return (prior,t)
    let (k,t) ← field t
    let (v,t) ← read (← take [.colon] t)
    let updated := Expr.put prior k v
    if let some t := take [.rc] t then return (updated,t)
    entries read fuel updated (← take [.comma] t)

def primary (read : Reader Expr) (t : Tokens) : Option (Expr × Tokens) := do
  if let some (v,t) := literal t then return (.literal v,t)
  if let some t := take [.lc] t then return ← entries read 16 .blank t
  if let some t := take [.lb,.rb] t then return (.array,t)
  if let some t := take [.word "function"] t then
    let (fx,t) ← body t
    return (.function fx,t)
  if let some t := take [.word "new"] t then
    let (ctor,t) ← word t
    guard (binding ctor || ["Boolean","Number","String","RegExp","Date"].contains ctor)
    let (args,t) ← literals .rp 4 (← take [.lp] t)
    return (.construct ctor args,t)
  if let some t := take [.lp,.word "function",.lp,.rp,.lc,.word "return"] t then
    sameLine t
    let t ← finish (← take [.word "arguments"] t)
    return (.arguments,← take [.rp,.lp,.rp] t)
  if let some t := take [.lp] t then
    let (v,t) ← read t
    return (v,← take [.rp] t)
  if let some t := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] t then
    let (b,t) ← base t
    let (k,t) ← stringField (← take [.comma] t)
    return (.snapshot b k,← take [.rp] t)
  let (b,t) ← base t
  if let some t := take [.dot,.word "hasOwnProperty",.lp] t then
    let (k,t) ← stringField t
    return (.own b k,← take [.rp] t)
  if let some (k,t) := dotField false t then return (.lookup b k,t)
  return (.ref b,t)

def unary (read : Reader Expr) (t : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.word "typeof"] t then
    let (e,t) ← primary read t
    return (.typeOf e,t)
  primary read t

def comparison (read : Reader Expr) (t : Tokens) : Option (Expr × Tokens) := do
  let (x,t) ← unary read t
  if let some t := take [.same] t then
    let (y,t) ← unary read t
    return (.strict x y,t)
  return (x,t)

def expression : Nat → Reader Expr
  | 0,_ => none
  | fuel+1,t => do
    let (x,t) ← comparison (expression fuel) t
    if let some t := take [.both] t then
      let (y,t) ← comparison (expression fuel) t
      return (.both x y,t)
    return (x,t)

def term := expression 12

def create (t : Tokens) : Option (Create × Tokens) := do
  let t ← take [.word "Object",.dot,.word "create",.lp] t
  let null := take [.word "null"] t
  let t ← null <|> take [.lc,.rc] t
  if let some t := take [.rp] t then return (⟨null.isSome,none⟩,t)
  let (source,t) ← term (← take [.comma] t)
  return (⟨null.isSome,some source⟩,← take [.rp] t)
end Read
end JsProof.Test262.ObjectCreate
