import Test262FunctionOriginSyntax

/-!
Closed dynamic code. Both eval and Function input are decoded as strings,
checked for ASCII, tokenized and consumed to the end before acceptance.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word name generatorExpr supplied Reader)

def inner (s : Text) : Option Tokens := do
  guard (s.all (fun n => n < 128))
  Runtime.Lex.scan false (s.length+1) false (s.map Char.ofNat)

def closure (ts : Tokens) : Option (String × Tokens) := do
  let (realm,t) ← name ts
  let ⟨.str s,_⟩::rest ← take [.dot,.word "eval",.lp] t | none
  let inside ← take [.lp] (← inner s)
  let head := (take [.number 0,.comma] inside).getD inside
  let [] ← take [.rp] (← generatorExpr head) | none
  return (realm,← take [.rp] rest)

def body : Reader Body
  | ⟨.rb,_⟩::ts => some (.empty,ts)
  | ⟨.str s,_⟩::⟨.rb,_⟩::ts => do
    let [] ← take [.word "calls",.addEq,.number 1,.semi] (← inner s) | none
    return (.increment,ts)
  | _ => none

def global (ts : Tokens) : Option ((String × Brand) × Tokens) := do
  let (x,t) ← name ts
  let (word,t) ← word (← take [.dot] t)
  return ((x,← Brand.global word),t)

def reference (ts : Tokens) : Option (Reference × Tokens) := do
  if let some ((x,b),t) := global ts then return (.global x b,t)
  let (x,t) ← name ts
  return (.alias x,t)

def expected (ts : Tokens) : Option (Expected × Tokens) := do
  let (r,t) ← reference ts
  if let some tail := take [.dot,.word "prototype"] t then return (.prototype r,tail)
  let .alias x := r | none
  return (.captured x,t)

def recipe (ts : Tokens) : Option (Recipe × Tokens) := do
  if let some t := take [.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,
      .word "global",.semi] ts then return (.realm,t)
  if let some t := take [.word "new"] ts then
    let (x,t) ← name t
    if let some after := take [.dot,.word "Function",.lp,.rp,.semi] t then
      return (.actor x,after)
    let (src,t) ← name (← take [.dot,.word "Proxy",.lp] t)
    return (.wrap .proxy x src,← take [.comma,.lc,.rc,.rp,.semi] t)
  if let some t := take [.word "Reflect",.dot,.word "construct",.lp] ts then
    let (f,t) ← reference t
    let (code,t) ← body (← take [.comma,.lb] t)
    let (c,t) ← name (← take [.comma] t)
    return (.reflect f code c,← take [.rp,.semi] t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    if let some (realm,tail) := closure t then
      return (.generatorProto realm,← take [.dot,.word "prototype",.rp,.semi] tail)
    let (fn,t) ← name t
    return (.capture fn,← take [.dot,.word "prototype",.rp,.semi] t)
  if let some (realm,t) := closure ts then
    if let some tail := take [.dot,.word "constructor",.semi] t then
      return (.generatorCtor realm,tail)
    return (.generator realm,← take [.semi] t)
  let (x,t) ← name ts
  if let some tail := take [.lp,.rp,.semi] t then return (.invoke x,tail)
  let (target,t) ← name (← take [.dot,.word "Function",.dot,.word "prototype",
    .dot,.word "bind",.dot,.word "call",.lp] t)
  return (.wrap .bound x target,← take [.rp,.semi] t)

end Read
end JsProof.Test262.FunctionOrigin
