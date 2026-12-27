import Test262ObjectCreateTailSyntax

/-!
Read the complete body. A helper global cannot be shadowed, and the
postfix operator is subject to the no-LineTerminator restriction.
Only the recorded loop variable may be pushed or compared.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreateTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ObjectCreate.Read (slot stringField term finish)
open ObjectBox.Read (endStatement assertionEnd)

def boolean : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def loop (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← slot (← take [.lp,.word "var"] t)
  let (src,t) ← slot (← take [.word "in"] t)
  let t ← take [.rp,.lc] t
  if let some t := take [.word "if",.lp,.word src,.dot,.word "hasOwnProperty",.lp,.word x,
      .rp,.rp,.lc] t then
    let (buf,t) ← slot t
    let t ← finish (← take [.dot,.word "push",.lp,.word x,.rp] t)
    return (.loop x src (.save buf),← take [.rc] t)
  let (buf,t) ← slot (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  let (i,t) ← slot (← take [.lb] t)
  ProxyOrigin.Read.sameLine t
  let t ← take [.increment,.rb,.word "!==",.word x,.both,.word src,.dot,
    .word "hasOwnProperty",.lp,.word x,.rp,.comma] t
  let (expected,t) ← boolean t
  let rest ← assertionEnd t
  return (.loop x src (.compare buf i expected),← take [.rc] rest)

def verify (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← slot (← take [.lp] t)
  let (.string field,t) ← stringField (← take [.comma] t) | none
  let (e,t) ← boolean (← take [.comma,.lc,.word "enumerable",.colon] t)
  let (c,t) ← boolean (← take [.comma,.word "configurable",.colon] t)
  let t := (take [.comma] t).getD t
  return (.verify x field e c,← endStatement (← take [.rc,.rp] t))

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "verifyProperty"] t then return ← verify t
  if let some t := take [.word "for"] t then return ← loop t
  if let some t := take [.word "if",.lp] t then
    let (condition,t) ← term t
    let (x,t) ← slot (← take [.rp,.lc] t)
    let (v,t) ← boolean (← take [.eq] t)
    return (.branch condition x v,← finish t)
  let (c,t) ← ObjectCreate.Read.command t
  return (.ordinary c,t)

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    let (c,t) ← command t
    let (cs,t) ← commands fuel t
    return (c::cs,t)
end Read

def parse (ts : Tokens) : Option Program := do
  guard (!ts.any (fun q => decide (q.lexeme = .word "isEnumerable")))
  let (cs,[]) ← Read.commands (ts.length+1) ts | none
  return ⟨cs⟩
end JsProof.Test262.ObjectCreateTail
