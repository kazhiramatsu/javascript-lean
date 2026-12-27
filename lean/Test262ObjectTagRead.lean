import Test262ObjectTagTerms

/-!
Distinguish direct invocation from a call using an explicitly evaluated
receiver. The assertion grammar permits no hidden statement in a callback.
A trailing semicolon or source end terminates each tag update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
def call (t : Tokens) : Option (Call × Tokens) := do
  if let some t := take intrinsic t then
    if let some t := take [.lp,.rp] t then return (⟨.direct,.prototype .object⟩,t)
    let (v,t) ← expr (← take [.dot,.word "call",.lp] t)
    return (⟨.builtin,v⟩,← take [.rp] t)
  if let some (x,rest) := slot t then
    if let some rest := take [.dot,.word "call",.lp] rest then
      let (v,rest) ← expr rest
      return (⟨.alias x,v⟩,← take [.rp] rest)
  if let some t := take [.lc,.rc,.dot,.word "toString",.lp,.rp] t then
    return (⟨.direct,.blank⟩,t)
  let (x,t) ← slot t
  return (⟨.direct,.slot x⟩,← take [.dot,.word "toString",.lp,.rp] t)

def term (t : Tokens) : Option (Term × Tokens) := do
  if let some (a,t) := call t then return (.invoke a,t)
  if let some t := take intrinsic t then
    if let some t := take [.dot,.word "hasOwnProperty",.lp] t then
      let (s,t) ← string t
      guard (decide (s = GeneratorMeta.ascii "prototype"))
      return (.hasPrototype,← take [.rp] t)
  let (v,t) ← expr t
  return (.value v,t)

def assertion (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "throws",.lp] t then
    let (which,t) ← word t
    guard (which == "TypeError" || which == "Test262Error")
    let t ← take [.comma,.word "function",.lp,.rp,.lc] t
    -- At statement start a leading brace denotes a block.
    guard ((take [.lc] t).isNone)
    let (op,t) ← call t
    return (.throws (which == "Test262Error") op,← assertionEnd (← endBody t))
  let (x,t) ← term (← take [.word "sameValue",.lp] t)
  let (y,t) ← term (← take [.comma] t)
  return (.same x y,← assertionEnd t)

def attributes (t : Tokens) : Option ((Option Bool × Attribute) × Tokens) := do
  let (flags,t) := match take [.word "configurable",.colon,.word "true",.comma] t with
    | some rest => (some true,rest)
    | none => (none,t)
  if let some t := take [.word "get",.colon] t then
    let (body,t) ← getter t
    return ((flags,.getter body),← endObject t)
  let (v,t) ← expr (← take [.word "value",.colon] t)
  return ((flags,.data v),← endObject t)

def declaration (lexical : Bool) (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← slot t
  if let some t := take [.eq] t then
    let (v,t) ← expr t
    return (.declare lexical x (some v),← endStatement t)
  return (.declare lexical x none,← endStatement t)

-- The unparenthesized target is an identifier or property access.
-- In particular, a following bracket may belong to an arrow body.
def tagTarget : Expr → Bool
  | .slot _ | .prototype _ | .math | .json | .field .. => true
  | _ => false

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert",.dot] t then return ← assertion t
  if let some t := take [.word "var"] t then return ← declaration false t
  if let some t := take [.word "let"] t then return ← declaration true t
  if let some t := take [.word "Object",.dot,.word "defineProperty",.lp] t then
    let (base,t) ← expr t
    let t ← take [.comma,.lc] (← take symbol (← take [.comma] t))
    let ((flags,entry),t) ← attributes t
    return (.install base flags entry,← endStatement (← take [.rp] t))
  if let some t := take [.word "delete"] t then
    let (base,t) ← expr t
    guard (tagTarget base)
    return (.remove base,← endStatement (← take tagged t))
  if let some (x,rest) := slot t then
    if let some rest := take [.dot,.word "revoke",.lp,.rp] rest then
      return (.revoke x,← endStatement rest)
    if let some rest := take [.eq] rest then
      let (v,t) ← expr rest
      return (.assign x v,← endStatement t)
  if let some (name,_) := word t then guard ((native name).isSome || binding name)
  else failure
  let (base,t) ← expr t
  guard (tagTarget base)
  let (rhs,t) ← expr (← take [.eq] (← take tagged t))
  return (.put base rhs,← endStatement t)

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (cmd,t) ← command t
    return cmd :: (← commands n t)

end Read

def parse (t : Tokens) : Option Program := do return ⟨← Read.commands (t.length+1) t⟩
end JsProof.Test262.ObjectTag
