import Test262EnumerateAccess

/-!
Require the argument, the exact harness assertion, and the full callback
bodies. Binding and reassignment are distinct. An optional map projection
is confined to reading the key of each freshly allocated entry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (Reader take name)
open ProxyCall.Read (assertionEnd)
open ProxyOrigin.Read (sameLine)

def mapKeys (ts : Tokens) : Option Tokens := do
  let t ← take [.dot,.word "map",.lp] ts
  if let some t := take [.word "function",.lp] t then
    let (x,t) ← name t
    let t ← take [.rp,.lc,.word "return"] t
    sameLine t
    let t ← take [.word x,.lb,.number 0,.rb] t
    return ← take [.rc,.rp] ((take [.semi] t).getD t)
  let (x,t) ← name t
  sameLine t
  take [.arrow,.word x,.lb,.number 0,.rb,.rp] t

def register (fresh : Bool) (x : String) (t : Tokens) : Option (Command × Tokens) := do
  let (q,t) ← query t
  if let some t := mapKeys t then
    let .enumerable .entries := q.method | none
    return (.request q (.store x fresh true),← take [.semi] t)
  return (.request q (.store x fresh false),← take [.semi] t)

def declaration (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← ProxyCall.Read.init t
  if let some pair := register true x t then return pair
  if let some t := take [.lp,.rp] t then
    sameLine t
    return (.arrow x,← take [.arrow,.lc,.rc,.semi] t)
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,.word "toString",
        .dot,.word "call",.lp] t then
    let (a,t) ← name t
    return (.tag x a,← take [.rp,.semi] t)
  let (a,t) ← input t
  return (.bind x a,← take [.semi] t)

def same (t : Tokens) : Option (Command × Tokens) := do
  if let some (q,t) := query t then
    let (v,t) ← atom (← take [.dot,.word "length",.comma] t)
    return (.request q (.length v),← assertionEnd t)
  let (term,t) ← view t
  let (a,t) ← atom (← take [.comma] t)
  return (.same term a,← assertionEnd t)

def compare (t : Tokens) : Option (Command × Tokens) := do
  if let some (q,t) := query t then
    let (a,t) ← input (← take [.comma] t)
    return (.request q (.compare a),← assertionEnd t)
  let (x,t) ← name t
  let (a,t) ← input (← take [.comma] t)
  return (.compare x a,← assertionEnd t)

def catches (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.word "TypeError",.comma] t
  let (counter,t) ← match take [.word "function",.lp,.rp,.lc] t with
    | some t => some (none,t)
    | none => do
      let t ← take [.lp,.rp] t
      sameLine t
      let (x,t) ← name (← take [.arrow,.lc] t)
      sameLine t
      pure (some x,← take [.increment,.semi] t)
  let (q,t) ← query t
  return (.request q (.throws counter),← assertionEnd (← take [.semi,.rc] t))

def assertion (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.lp] t then
    let (term,t) ← view t
    return (.same term (.literal (flag true)),← assertionEnd t)
  if let some t := take [.dot,.word "sameValue",.lp] t then return ← same t
  if let some t := take [.dot,.word "compareArray",.lp] t then return ← compare t
  catches (← take [.dot,.word "throws",.lp] t)

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert"] t then return ← assertion t
  if let some t := take [.word "let"] t then
    let (x,t) ← name t
    return (.counter x,← take [.eq,.number 0,.semi] t)
  if let some t := take [.word "delete"] t then
    let (x,t) ← name t
    let (k,t) ← member t
    return (.erase x k,← take [.semi] t)
  if let some pair := declaration t then return pair
  if let some pair := define t then return pair
  if let some (q,t) := query t then return (.request q .discard,← take [.semi] t)
  let (x,t) ← name t
  if let some t := take [.eq] t then return ← register false x t
  let (k,t) ← member t
  let (a,t) ← atom (← take [.eq] t)
  return (.set x k a,← take [.semi] t)

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    let (c,t) ← command t
    let (rest,t) ← commands fuel t
    return (c::rest,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (commands,[]) ← Read.commands (ts.length+1) ts | none
  return ⟨commands⟩
end JsProof.Test262.Enumerate
