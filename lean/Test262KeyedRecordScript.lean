import Test262KeyedRecordSyntax

/-!
Calls through a method alias, a direct method on the receiver, and an
explicit prototype call retain different method-resolution paths. Each
assignment changes the designated property. Every observed expectation
is decoded from the body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
namespace Read
open KeyedTable.Read (take word text label kind leaf Reader datum)
open KeyedScan (operation)

def rejects : Reader Cmd := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t
  if let some t := take [.lp,.rp,.arrow] t then
    if let some t := take [.lc] t then
      let (c,t) ← call t
      return (.rejects c,← label (← take [.semi,.rc] t))
    let (c,t) ← call t
    return (.rejects c,← label t)
  let (c,t) ← call (← take [.word "function",.lp,.rp,.lc] t)
  return (.rejects c,← label (← take [.semi,.rc] t))

def inspection : Reader Cmd := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  if let some (⟨.decimal n,_,_⟩::t) := take [.word "coercionCalls",.comma] t then
    guard (decide (n < 2^53))
    return (.count n,← label t)
  if let some t := take [.word "typeof"] t then
    let (op,t) ← operation t
    let (s,t) ← text (← take [.comma] t)
    return (.inspect op (.aliasType s),← label t)
  let t ← take [.word "Object",.dot] t
  if let some t := take [.word "isExtensible",.lp] t then
    let (op,t) ← member t
    let (.flag b,t) ← datum (← take [.rp,.comma] t) | none
    return (.inspect op (.extensible b),← label t)
  if let some t := take [.word "getPrototypeOf",.lp] t then
    let (op,t) ← member t
    return (.inspect op .parent,← label (← take [.rp,.comma,.word "Function",.dot,.word "prototype"] t))
  let t ← take [.word "prototype",.dot,.word "toString",.dot,.word "call",.lp] t
  let (op,t) ← member t
  let (s,t) ← text (← take [.rp,.comma] t)
  return (.inspect op (.tag s),← label t)

def input : Reader Input := fun t => do
  if let some t := take [.lc,.rc] t then return (.object,t)
  if let some t := take [.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,
      .word "++",.word "coercionCalls",.semi,.word "return"] t then
    let (v,t) ← size t
    let t ← take [.semi,.rc,.comma,.rc] t <|> take [.semi,.rc,.rc] t
    return (.coercion v,t)
  let (v,t) ← size t
  return (.ordinary v,t)

def write : Reader Cmd := fun t => do
  let (x,t) ← name t
  let (k,t) ← word (← take [.dot] t)
  let k ← match k with
    | "size" => some Property.size
    | "has" => some .has
    | "keys" => some .keys
    | _ => none
  let (v,t) ← input (← take [.eq] t)
  if let .object := v then
    if let .size := k then none
  return (.write x k v,t)

def declare : Reader Cmd := fun t => do
  if let some t := take [.word "let",.word "coercionCalls",.eq,.decimal 0] t then
    return (.beginCount,t)
  let t ← take [.word "let"] t <|> take [.word "const"] t
  if let some (x,t) := name t then
    let (v,t) ← expr (← take [.eq] t)
    return (.declare x v,t)
  let (x,t) ← operation t
  let (op,t) ← member (← take [.eq] t)
  guard (decide (x = op))
  return (.alias op,t)

def command : Reader Cmd := fun t => do
  if let some found := cls t then return found
  let (cmd,t) ← declare t <|> rejects t <|> inspection t <|> write t
  return (cmd,← take [.semi] t)

def commands : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← command t
    return x::(← commands n t)

end Read

def parse (t : Tokens) : Option Program := do
  let xs ← Read.commands 96 t
  guard (xs.any Cmd.observes)
  return ⟨xs⟩
end JsProof.Test262.KeyedRecord
