import Test262UpdateTerms

/-!
Every check is retained in order. The only conditional form enters a
fully parsed throw arm on inequality. The alternative contains at
most one further check, sequenced only on normal completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
open Compound.Read (binding)


def diagnostic (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] t
  sameLine t
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  if let some t := take [.plus,.lp] t then
    let (_,t) ← expr t
    return ← take [.rp,.rp,.semi] t
  take [.rp,.semi] t

def condition (t : Tokens) : Option (Command × Tokens) := do
  let (e,t) ← expr (← take [.word "if",.lp] t)
  let (v,t) ← expected (← take [.word "!=="] t)
  let t ← diagnostic (← take [.rp,.lc] t)
  return (.check .strict e v,← take [.rc] t)

def conditionals (t : Tokens) : Option (List Command × Tokens) := do
  let (c,t) ← condition t
  if let some t := take [.word "else",.lc] t then
    let (second,t) ← condition t
    return ([c,second],← take [.rc] t)
  return ([c],t)

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp] t then
    let (e,t) ← expr t
    let (want,t) ← expected (← take [.comma] t)
    return (.check .same e want,← assertionEnd t)
  if let some t := take [.word "var"] t then
    let (x,t) ← binding t
    if let some t := take [.eq] t then
      let (v,t) ← init t
      return (.initialize x v,← endStatement t)
    return (.declare x,← endStatement t)
  let (e,t) ← subject t
  match e with
  | .read target =>
    let (v,t) ← literal (← take [.eq] t)
    return (.assign target v,← endStatement t)
  | .update op ref => return (.run op ref,← endStatement t)

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    if let some (checks,t) := conditionals t then
      let (more,tail) ← commands fuel t
      return (checks ++ more,tail)
    let (c,t) ← command t
    let (more,tail) ← commands fuel t
    return (c::more,tail)
end Read

def parse (t : Tokens) : Option Program := do
  let (cs,[]) ← Read.commands (t.length+1) t | none
  return ⟨cs⟩
end JsProof.Test262.Update
