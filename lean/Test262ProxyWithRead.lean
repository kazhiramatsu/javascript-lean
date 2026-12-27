import Test262ProxyWithScope

/-!
Match complete statements. Both symbol lookup stages and all keys,
getters, descriptor fields and harness calls are represented.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take Reader)
open ProxyCall.Read (name assertionEnd)

def declaration : Nat → List String → Reader Command
  | 0,_,_ => none
  | n+1,before,ts => do
    let (x,t) ← name ts
    let names := before ++ [x]
    if let some rest := take [.comma] t then return ← declaration n names rest
    if let some rest := take [.semi] t then return (.declare names none,rest)
    let (value,t) ← init (← take [.eq] t)
    return (.declare names (some value),← take [.semi] t)

def descriptor (t : Tokens) : Option ((Key × Fields) × Tokens) := do
  let (k,t) ← ProxyOrigin.Read.stringKey (← take [.comma] t)
  let (d,t) ← ProxyOrigin.Read.descriptor (← take [.comma] t)
  return ((k,d),← take [.rp,.semi] t)

def define (ts : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← name ts
  if let some ((k,d),t) := descriptor t then return (.define x k d,t)
  let (nested,t) ← match symbolIndex t with
    | none => do
      let t ← take [.comma,.word "Symbol",.dot,.word "unscopables"] t
      pure (none,t)
    | some t => do
      let (k,t) ← ProxyOrigin.Read.stringKey (← take [.comma] t)
      pure (some k,t)
  let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
  let (g,t) ← getter t
  return (.install x nested g,← take [.rc,.rp,.semi] t)

def assign (ts : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← name ts
  if let some rest := take [.dot,.word "revoke",.lp,.rp,.semi] t then return (.revoke x,rest)
  if let some rest := take [.eq] t then
    let (v,t) ← atom rest
    return (.assign x v,← take [.semi] t)
  let t ← symbolIndex t
  if let some rest := take [.dot] t then
    let (k,t) ← reference rest
    let (a,t) ← atom (← take [.eq] t)
    return (.changeMask x k a,← take [.semi] t)
  let (v,t) ← init (← take [.eq] t)
  return (.mask x v,← take [.semi] t)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "var"] ts then return ← declaration 10 [] t
  if let some t := take [.word "Object",.dot,.word "defineProperty",.lp] ts then
    return ← define t
  if let some t := take [.word "Object",.dot,.word "preventExtensions",.lp] ts then
    let (x,t) ← name t
    return (.prevent x,← take [.rp,.semi] t)
  if let some t := sameHead ts then
    let (a,t) ← inspect t
    let (b,t) ← expected t
    return (.same a b,t)
  if let some (k,t) := catchHead ts then
    let (b,t) ← block t
    return (.raises k b,← assertionEnd (← take [.rc] t))
  if let some t := take [.word "assert",.dot,.word "compareArray",.lp] ts then
    let (x,t) ← name t
    let (es,t) ← strings 20 (← take [.comma,.lb] t)
    return (.compare x es,← assertionEnd t)
  if let some t := take [.word "verifyProperty",.lp] ts then
    let (x,t) ← name t
    let ((k,d),t) ← descriptor t
    return (.verify x k d,t)
  if let some (b,t) := block ts then return (.block b,t)
  assign ts

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← command ts
    return c::(← commands n t)
end Read

def parse (ts : Tokens) : Option Program := do
  return ⟨← Read.commands 40 ts⟩
end JsProof.Test262.ProxyWith
