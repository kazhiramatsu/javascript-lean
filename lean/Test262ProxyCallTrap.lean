import Test262ProxyCallTerms

/-!
Read handler registrations and all trap statements. A line break
between return and its expression is never silently erased.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)

def inner (ts : Tokens) : Option (Inner × Tokens) := do
  if let some (x,t) := init ts then
    let (v,t) ← term t
    return (.bind x v,← take [.semi] t)
  if let some (a,t) := assertion ts then return (.check a,t)
  if let some (("setPrototypeOf",x),t) := built ts then
    let (y,t) ← second t
    return (.reparent x y,← take [.semi] t)
  let (x,t) ← name ts
  let (v,t) ← term (← take [.eq] t)
  return (.assign x v,← take [.semi] t)

def fromTarget (m x : String) (t : Tokens) : Option (Exit × Tokens) := do
  if m == "getOwnPropertyDescriptor" then
    let (y,t) ← second t
    return (.own x y,t)
  let t ← take [.rp] t
  if m == "isExtensible" then return (.extensible x,t)
  if m == "preventExtensions" then return (.prevent x,t)
  return (.keys (← keys m) x,t)

def result (ts : Tokens) : Option (Exit × Tokens) := do
  sameLine ts
  if let some (p,t) := built ts then return ← fromTarget p.1 p.2 t
  if let some t := take [.word "delete"] ts then
    let (x,t) ← name t
    let (y,t) ← name (← take [.lb] t)
    return (.remove x y,← take [.rb] t)
  if let some t := take [.word "new"] ts then
    let (x,t) ← name t
    let (xs,t) ← terms .rp 8 (← take [.lp] t)
    return (.construct x xs,t)
  if let some t := take [.lc] ts then
    if let some rest := take [.rc] t then return (.object,rest)
    let (field,t) ← word t
    guard (field != "__proto__")
    let (x,t) ← name (← take [.colon] t)
    let (y,t) ← name (← take [.plus] t)
    return (.add field x y,← take [.rc] t)
  let (a,t) ← term ts
  if let some rest := take [.word "in"] t then
    let .binding x := a | none
    let (y,t) ← name rest
    return (.has x y,t)
  return (.term a,t)

def body : Nat → Reader (List Inner × Exit)
  | 0,_ => none
  | fuel+1,ts => do
    if let some rest := take [.rc] ts then return (([],.term (.value .undef)),rest)
    if let some t := take [.word "return"] ts then
      let (v,t) ← result t
      return (([],v),← take [.semi,.rc] t)
    let (c,t) ← inner ts
    let ((work,v),t) ← body fuel t
    return ((c::work,v),t)

def trap (ts : Tokens) : Option (Trap × Tokens) := do
  let wrapped := take [.word "allowProxyTraps",.lp] ts
  let (m,t) ← word (← take [.lc] (wrapped.getD ts))
  let method ← ProxyOrigin.Method.ofName m
  let (xs,t) ← ProxyOrigin.Read.params 6 [] (← take [.colon,.word "function",.lp] t)
  guard (xs.all allowed)
  let ((work,v),t) ← body 18 t
  let t ← take [.rc] ((take [.comma] t).getD t)
  let t ← if wrapped.isSome then take [.rp] t else some t
  let t ← match take [.semi] t with
    | some rest => some rest
    | none => do
      -- Only allow ASI immediately before the proxy's var declaration.
      guard (t.head?.any Runtime.Token.line)
      pure t
  return (⟨wrapped.isSome,method,xs,work,v⟩,t)

def registration (ts : Tokens) : Option ((String × Trap) × Tokens) := do
  let (x,t) ← init ts
  let (h,t) ← trap t
  return ((x,h),t)

def setup : Nat → List Intro → Reader Setup
  | 0,_,_ => none
  | fuel+1,before,ts => do
    if let some ((x,h),t) := registration ts then
      let (p,t) ← init t
      let (a,t) ← name (← take [.word "new",.word "Proxy",.lp] t)
      let (b,t) ← second t
      return (⟨before,x,h,p,a,b⟩,← take [.semi] t)
    let (i,t) ← introStmt ts
    setup fuel (before ++ [i]) t
end Read
end JsProof.Test262.ProxyCall
