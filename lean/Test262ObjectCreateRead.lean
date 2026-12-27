import Test262ObjectCreateExpression

/-!
Closed Scripts only. An expected exception is checked at the actual
creation, after evaluating its arguments. Reject the callback's unbound
this and distinguish an assignment from a declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (literal fields literals property)
open ObjectBox.Read (assertionEnd endStatement)

def assertion (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.lp] t then
    let (x,t) ← term t
    return (.assert x,← assertionEnd t)
  if let some t := take [.dot,.word "throws",.lp] t then
    let (err,t) ← word t
    guard (err == "RangeError" || err == "TypeError")
    let t ← take [.comma,.word "function",.lp,.rp,.lc] t
    let dest := slot t
    let t ← match dest with
      | none => some t
      | some (_,rest) => take [.eq] rest
    let (spec,tail) ← create t
    guard (!(t.take (t.length - tail.length)).any (fun q => decide (q.lexeme = .word "this")))
    let rest ← assertionEnd (← finish tail)
    return (.throws (err == "RangeError") (dest.map Prod.fst) spec,rest)
  let t ← take [.dot,.word "sameValue",.lp] t
  let (x,t) ← term t
  let (y,t) ← term (← take [.comma] t)
  return (.same x y,← assertionEnd t)

def enumeration (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← slot (← take [.lp,.word "var"] t)
  let (b,t) ← base (← take [.word "in"] t)
  let t ← take [.rp,.lc,.word "if",.lp,.word x,.same] t
  let (k,t) ← stringField t
  let (dest,t) ← slot (← take [.rp,.lc] t)
  let t ← finish (← take [.eq,.word "true"] t)
  return (.enumerate x b k dest,← take [.rc] t)

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert"] t then return ← assertion t
  if let some t := take [.word "for"] t then return ← enumeration t
  if let some t := take [.word "var"] t then
    let (x,t) ← slot t
    let t ← take [.eq] t
    if let some (spec,t) := create t then
      return (.create (some x) spec,← endStatement t)
    let (v,t) ← term t
    return (.declare x v,← endStatement t)
  if let some t := take [.word "Object",.dot,.word "defineProperty",.lp] t then
    let (b,t) ← base t
    let (k,t) ← stringField (← take [.comma] t)
    let (v,t) ← term (← take [.comma] t)
    return (.define b k v,← endStatement (← take [.rp] t))
  if let some (spec,t) := create t then
    return (.create none spec,← endStatement t)
  if let some t := take [.word "delete"] t then
    let (b,t) ← base t
    let (k,t) ← dotField false t
    return (.remove b k,← endStatement t)
  let (b,t) ← base t
  let (k,t) ← dotField true t
  let (v,t) ← term (← take [.eq] t)
  return (.assign b k v,← endStatement t)

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    let (c,t) ← command t
    let (cs,t) ← commands fuel t
    return (c::cs,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (cs,[]) ← Read.commands (ts.length+1) ts | none
  return ⟨cs⟩
end JsProof.Test262.ObjectCreate
