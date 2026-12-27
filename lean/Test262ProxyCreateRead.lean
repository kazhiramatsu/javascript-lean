import Test262ProxyCreateTerms

/-!
Order observations bind the names snapshot and both indexOf results. They are
terminal so that none of the three local declarations is silently reused.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (literal primitive sameLine stringKey)

def position (base field : String) (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← init ts
  let rest ← take [.word base,.dot,.word "indexOf",.lp,.str (GeneratorMeta.ascii field),
    .rp,.semi] t
  return (x,rest)

def ordering (ts : Tokens) : Option Command := do
  let (keys,t) ← init ts
  let (base,t) ← ref (← take [.word "Object",.dot,.word "getOwnPropertyNames",.lp] t)
  let (len,t) ← position keys "length" (← take [.rp,.semi] t)
  let (name,t) ← position keys "name" t
  guard (keys != len && keys != name && len != name)
  let t ← take [.word "assert",.lp,.word len,ge,.number 0,.both,
    .word name,.same,.word len,.plus,.number 1] t
  let [] ← message t | none
  return (.observe (.order base keys len name) .truth)

def verify (ts : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← ref ts
  let (k,t) ← stringKey (← take [.comma] t)
  let (d,t) ← ProxyOrigin.Read.descriptor (← take [.comma] t)
  let some (.primitive v) := d.value | none
  let some w := d.writable | none
  let some e := d.enumerable | none
  let some c := d.configurable | none
  return (.verify x k (.descriptor (some v) w e c),← take [.rp,.semi] t)

def callback (ts : Tokens) : Option Tokens := do
  if let some t := take [.word "function",.lp,.rp,.lc] ts then return t
  let t ← take [.lp,.rp] ts
  sameLine t
  take [.arrow,.lc] t

def statement (ts : Tokens) : Option (Command × Tokens) := do
  if let some (x,t) := init ts then
    let (v,t) ← initExpr t
    return (.declare x v,← take [.semi] t)
  if let some t := take [.word "verifyProperty",.lp] ts then return ← verify t
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] ts then
    let (e,t) ← expr (← callback t)
    return (.observe e .typeError,← take [.semi,.rc,.rp,.semi] t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then
    let (e,t) ← expr t
    let (v,t) ← expected (← take [.comma] t)
    return (.observe e (.same v),← message t)
  if let some t := take [.word "assert",.lp] ts then
    let (e,t) ← expr t
    return (.observe e .truth,← message t)
  let (r,t) ← ref ts
  return (.invoke r,← take [.lp,.rp,.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    if let some final := ordering ts then return [final]
    let (c,rest) ← statement ts
    return c :: (← commands fuel rest)
end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands 32 ts⟩
end JsProof.Test262.ProxyCreate
