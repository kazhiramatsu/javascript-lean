import Test262LegacyAccessorsTerms

/-!
Closed ordinary Scripts. Bare declarations and comma lists retain source
order. A thrown exception must come from a method call. Descriptor-only
metadata checks have their own single-statement production.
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

def verifyTail (t : Tokens) : Option ((Key × List (Key × V)) × Tokens) := do
  let (k,t) ← stringKey (← take [.comma] t)
  let (entries,t) ← fields 8 (← take [.comma,.lc] t)
  return ((k,entries),← endStatement (← take [.rp] t))

def metadata (t : Tokens) : Option (Metadata × Tokens) := do
  let t ← take [.word "verifyProperty",.lp,.word "Object",.dot,.word "prototype"] t
  if let some t := take [.dot] t then
    let (m,t) ← method t
    let ((k,fields),t) ← verifyTail t
    return (⟨.method m,k,fields⟩,t)
  let ((k,fields),t) ← verifyTail t
  return (⟨.prototype,k,fields⟩,t)

def declarations : Nat → Reader (List Command)
  | 0,_ => none
  | fuel+1,t => do
    let (x,t) ← slot t
    let (v,t) ← if let some t := take [.eq] t then do
      let (v,t) ← term t
      pure (some v,t)
    else pure (none,t)
    let cmd := Command.declare x v
    if let some t := take [.comma] t then
      let (cs,t) ← declarations fuel t
      return (cmd::cs,t)
    return ([cmd],← endStatement t)

def assertion (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "throws",.lp] t then
    let (which,t) ← word t
    guard (which == "TypeError" || which == "Test262Error")
    let t ← take [.comma,.word "function",.lp,.rp,.lc] t
    let (op,t) ← legacy t
    let t ← take [.rc] ((take [.semi] t).getD t)
    return (.throws (which == "Test262Error") op,← assertionEnd t)
  let t ← take [.word "sameValue",.lp] t
  let (x,t) ← term t
  let (y,t) ← term (← take [.comma] t)
  return (.same x y,← assertionEnd t)

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert",.dot] t then return ← assertion t
  if let some t := take [.word "verifyProperty",.lp] t then
    let (x,t) ← slot t
    let ((k,fields),t) ← verifyTail t
    guard (userField k)
    return (.verify x k fields,t)
  if let some (x,rest) := slot t then
    if let some rest := take [.eq] rest then
      let (v,t) ← term rest
      return (.assign (some x) v,← endStatement t)
  if let some (action,t) := legacy t then return (.assign none (.invoke action),← endStatement t)
  guard (take [.word "Object",.dot,.word "defineProperty",.lp] t).isSome
  let (e,t) ← expr t
  return (.assign none (.expr e),← endStatement t)

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    if let some t := take [.word "var"] t then
      let (cs,t) ← declarations 8 t
      let (rest,t) ← commands fuel t
      return (cs ++ rest,t)
    let (c,t) ← command t
    let (rest,t) ← commands fuel t
    return (c::rest,t)
end Read

def parse (ts : Tokens) : Option Program := do
  if let some (p,[]) := Read.metadata ts then return .metadata p
  let (cs,[]) ← Read.commands (ts.length+1) ts | none
  return .script cs
end JsProof.Test262.LegacyAccessors
