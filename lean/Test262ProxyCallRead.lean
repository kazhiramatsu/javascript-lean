import Test262ProxyCallTrap

/-!
Read every operation that can dispatch an internal method. A Proxy
method selection is determined later from actual receiver identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take Reader)

def objectRequest (m x : String) (t : Tokens) : Option (Request × Tokens) := do
  if m == "setPrototypeOf" then
    let (y,t) ← second t
    return (.reparent x y,t)
  if m == "getOwnPropertyDescriptor" || m == "defineProperty" then
    let (k,t) ← keyExpr (← take [.comma] t)
    if m == "defineProperty" then
      let (y,t) ← second t
      return (.define x k y,t)
    return (.own x k,← take [.rp] t)
  let t ← take [.rp] t
  match m with
  | "getPrototypeOf" => return (.proto x,t)
  | "isExtensible" => return (.extensible x,t)
  | "preventExtensions" => return (.prevent x,t)
  | _ => return (.keys x (← keys m),t)

def hasRequest (ts : Tokens) : Option (Request × Tokens) := do
  let (k,t) ← keyExpr ts
  let t ← take [.word "in"] t
  if let some rest := take [.word "Object",.dot,.word "create",.lp] t then
    let (x,t) ← name rest
    return (.has x k true,← take [.rp] t)
  let (x,t) ← name t
  return (.has x k false,t)

def request (ts : Tokens) : Option (Request × Tokens) := do
  if let some ((m,x),t) := built ts then return ← objectRequest m x t
  if let some (r,t) := hasRequest ts then return (r,t)
  if let some t := take [.word "Reflect",.dot,.word "construct",.lp] ts then
    let (x,t) ← name t
    let (vs,t) ← terms .rb 8 (← take [.comma,.lb] t)
    let (ctor,t) ← second t
    return (.construct x vs (some ctor),t)
  if let some t := take [.word "new"] ts then
    let (x,t) ← name t
    let (vs,t) ← terms .rp 8 (← take [.lp] t)
    return (.construct x vs none,t)
  if let some t := take [.word "delete"] ts then
    let (x,t) ← name t
    let (k,t) ← member t
    return (.remove x k,t)
  let (x,t) ← name ts
  if let some tail := take [.dot,.word "call",.lp] t then
    let (c::vs,t) ← terms .rp 9 tail | none
    return (.apply x c vs,t)
  let (k,t) ← member t
  if let some tail := take [.eq] t then
    let (v,t) ← term tail
    return (.write x k v,t)
  return (.read x k,t)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some (a,t) := assertion ts then return (.observe a,t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (r,t) ← request t
    let (b,t) ← sameEnd t
    return (.run r (.check b),t)
  if let some (x,t) := init ts then
    if let some (r,rest) := request t then return (.run r (.save x),← take [.semi] rest)
  if let some (r,t) := request ts then return (.run r .discard,← take [.semi] t)
  if let some (i,t) := introStmt ts then return (.intro i,t)
  let (x,t) ← name ts
  let (v,t) ← term (← take [.eq] t)
  return (.reset x v,← take [.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (c,t) ← command ts
    return c::(← commands fuel t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (setup,rest) ← Read.setup 20 [] ts
  return ⟨setup,← Read.commands 40 rest⟩
end JsProof.Test262.ProxyCall
