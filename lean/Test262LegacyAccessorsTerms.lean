import Test262LegacyAccessorsSyntax

/-!
Read every object field and nested expression. The two callback shapes
with effects preserve the captured variable or thrown error. An unused
accessor has an ordinary callable identity even when lookup never calls it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open Legacy (Method Side)
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal property fields assertionEnd endStatement)

def slot (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (binding x)
  return (x,t)

def method (t : Tokens) : Option (Method × Tokens) := do
  let (x,t) ← word t
  return (← identify x,t)

def fn (t : Tokens) : Option (Function × Tokens) := do
  let t ← take [.lp,.rp,.lc] t
  if let some t := take [.rc] t then return (.noop,t)
  if let some t := take [.word "throw"] t then
    sameLine t
    let t ← take [.word "new",.word "Test262Error",.lp,.rp] t
    return (.thrower,← take [.rc] ((take [.semi] t).getD t))
  let (x,t) ← slot t
  let t ← take [.addEq,.number 1] t
  return (.increment x,← take [.rc] ((take [.semi] t).getD t))

def entries (read : Reader Expr) : Nat → Expr → Reader Expr
  | 0,_,_ => none
  | fuel+1,prior,t => do
    if let some t := take [.rc] t then return (prior,t)
    let (k,t) ← property t
    guard (userField k)
    let (value,t) ← read (← take [.colon] t)
    let next := Expr.put prior k value
    if let some t := take [.rc] t then return (next,t)
    entries read fuel next (← take [.comma] t)

def trap (t : Tokens) : Option (Trap × Tokens) := do
  let (k,t) ← word t
  if k == "defineProperty" then return (.define,t)
  if k == "getOwnPropertyDescriptor" then return (.own,t)
  guard (k == "getPrototypeOf")
  return (.parent,t)

def objectCall (read : Reader Expr) (t : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.word "prototype",.dot] t then
    let (m,t) ← method t
    return (.intrinsic m,t)
  let (m,t) ← word t
  let (base,t) ← read (← take [.lp] t)
  if m == "preventExtensions" then return (.prevent base,← take [.rp] t)
  if m == "create" then
    if let some t := take [.rp] t then return (.create base none,t)
    let (props,t) ← read (← take [.comma] t)
    return (.create base (some props),← take [.rp] t)
  let (k,t) ← stringKey (← take [.comma] t)
  guard (userField k)
  if m == "getOwnPropertyDescriptor" then return (.snapshot base k,← take [.rp] t)
  guard (m == "defineProperty")
  let (attrs,t) ← read (← take [.comma] t)
  return (.define base k attrs,← take [.rp] t)

def expression : Nat → Reader Expr
  | 0,_ => none
  | n+1,t => do
    if let some (v,t) := literal t then return (.literal v,t)
    if let some t := take [.word "typeof"] t then
      let (arg,t) ← expression n t
      return (.typeof arg,t)
    if let some t := take [.word "function"] t then
      let (body,t) ← fn t
      return (.function body,t)
    if let some t := take [.word "Symbol",.lp] t then
      let (.string s,t) ← stringKey t | none
      return (.symbol s,← take [.rp] t)
    if let some t := take [.word "new",.word "Proxy",.lp] t then
      let (target,t) ← expression n t
      let (hook,t) ← trap (← take [.comma,.lc] t)
      let (handler,t) ← expression n (← take [.colon] t)
      return (.proxy target hook handler,← take [.rc,.rp] t)
    if let some t := take [.word "Object",.dot] t then
      return ← objectCall (expression n) t
    if let some t := take [.lc] t then return ← entries (expression n) 10 .empty t
    let (x,t) ← slot t
    if let some t := take [.dot] t then
      let (field,t) ← word t
      guard (safeRead (key field))
      return (.lookup x (key field),t)
    return (.slot x,t)

def expr := expression 12

def legacy (t : Tokens) : Option (Call × Tokens) := do
  let (x,t) ← slot t
  let (m,t) ← word (← take [.dot] t)
  let (callee,t) ← if m == "call" then do
      let (recv,t) ← literal (← take [.lp] t)
      guard (decide (recv = .undef ∨ recv = .primitive .null))
      pure (Callee.explicit x recv,← take [.comma] t)
    else do
      pure (Callee.member x (← identify m),← take [.lp] t)
  let (arg,t) ← expr t
  if let some t := take [.rp] t then return (⟨callee,arg,none⟩,t)
  let (candidate,t) ← expr (← take [.comma] t)
  return (⟨callee,arg,some candidate⟩,← take [.rp] t)

def term (t : Tokens) : Option (Term × Tokens) := do
  if let some (action,t) := legacy t then return (.invoke action,t)
  let (e,t) ← expr t
  return (.expr e,t)
end Read
end JsProof.Test262.LegacyAccessors
