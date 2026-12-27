import Test262ProxyOriginPlan

/-!
The operation inside assert.throws, its expected constructor, and any subsequent
assertions on a saved descriptor are read separately. No assertion text is skipped.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name)

def subject (p : Plan) (t : Tokens) : Option Tokens :=
  if p.revocable then take [.word p.proxy,.dot,.word "proxy"] t else take [.word p.proxy] t

def member (t : Tokens) : Option (Key × Tokens) := do
  if let some rest := take [.dot] t then
    let (s,tail) ← word rest
    return (key s,tail)
  let (k,t) ← stringKey (← take [.lb] t)
  return (k,← take [.rb] t)

def builtin (p : Plan) (reflect : Bool) (ts : Tokens) : Option (Request × Tokens) := do
  let (x,t) ← word ts
  guard (!reflect || x == "setPrototypeOf")
  let t ← subject p (← take [.lp] t)
  match x with
  | "getPrototypeOf" => return (.getPrototypeOf,← take [.rp] t)
  | "setPrototypeOf" =>
    let (.ordinary ..,t) ← target (← take [.comma] t) | none
    return (.setPrototypeOf,← take [.rp] t)
  | "preventExtensions" => return (.preventExtensions,← take [.rp] t)
  | "isExtensible" => return (.isExtensible,← take [.rp] t)
  | "getOwnPropertyDescriptor" =>
    if let some rest := take [.rp] t then return (.own (key "undefined"),rest)
    let (k,t) ← stringKey (← take [.comma] t)
    return (.own k,← take [.rp] t)
  | "defineProperty" =>
    let ((k,d),rest) ← defineTail t
    return (.define k d,rest)
  | "keys" => return (.keys,← take [.rp] t)
  | _ => none

def request (p : Plan) (ts : Tokens) : Option (Request × Tokens) := do
  if let some rest := take [.word "Object",.dot] ts then return ← builtin p false rest
  if let some rest := take [.word "Reflect",.dot] ts then return ← builtin p true rest
  if let some rest := take [.word "new"] ts then
    return (.construct,← take [.lp,.rp] (← subject p rest))
  if let some rest := take [.word "delete"] ts then
    let (k,t) ← member (← subject p rest)
    return (.delete k,t)
  if let some (k,t) := stringKey ts then
    return (.has k,← subject p (← take [.word "in"] t))
  let t ← subject p ts
  if let some rest := take [.lp,.rp] t then return (.apply false,rest)
  if let some rest := take [.dot,.word "call",.lp,.rp] t then return (.apply true,rest)
  let (k,t) ← member t
  if let some rest := take [.eq] t then
    let (v,t) ← literal rest
    return (.write k v,t)
  return (.read k,t)

def expect (p : Plan) (ts : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← word ts
  let e ← match x with
    | "TypeError" => some ErrorKind.typeError
    | "Test262Error" => some ErrorKind.testError
    | _ => none
  let (op,t) ← request p (← take [.comma,.word "function",.lp,.rp,.lc] t)
  return (.throws e op,← take [.semi,.rc,.rp,.semi] t)

def verify (p : Plan) (ts : Tokens) : Option (Command × Tokens) := do
  if let some x := p.capture then
    if let some rest := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,.rp,
        .comma,.word "Object",.dot,.word "prototype",.rp,.semi] ts then
      return (.descriptor,rest)
  let (op,t) ← request p ts
  return (.array op,← take [.dot,.word "constructor",.comma,.word "Array",.rp,.semi] t)

def command (p : Plan) (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp] ts then return ← expect p t
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] ts then return ← verify p t
  if let some x := p.binding then
    if let some (c,t) := edit x ts then return (.change c,t)
  if p.revocable then
    if let some rest := take [.word p.proxy,.dot,.word "revoke",.lp,.rp,.semi] ts then
      return (.revoke,rest)
  let (op,t) ← request p ts
  return (.perform op,← take [.semi] t)

def commands (p : Plan) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (c,t) ← command p ts
    return c :: (← commands p fuel t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.plan ts
  return ⟨p,← Read.commands p 32 t⟩
end JsProof.Test262.ProxyOrigin
