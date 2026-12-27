import Test262ProxyWithHandlers

/-!
A with statement may wrap an inner with. A thrown statement from a
nested strict function is evaluated under its captured environment.
The outer Script itself must remain non-strict.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take Reader)
open ProxyCall.Read (name assertionEnd)

def op (ts : Tokens) : Option (Op × Tokens) := do
  if let some t := take [.lp] ts then
    let (x,t) ← reference t
    return (.read x false,← take [.rp,.semi] t)
  let (x,t) ← reference ts
  if let some rest := take [.semi] t then return (.read x false,rest)
  if let some rest := take [.lp,.rp,.semi] t then return (.read x true,rest)
  if let some rest := take [.eq] t then
    let (v,t) ← atom rest
    return (.store x v,← take [.semi] t)
  if let some rest := take [.addEq] t then
    let ⟨.number n,_⟩::rest := rest | none
    return (.update x (num n),← take [.semi] rest)
  ProxyOrigin.Read.sameLine t
  if let some rest := take [.increment,.semi] t then return (.update x (num 1),rest)
  return (.update x (.primitive (.number (.ofInt (-1)))),← take [.word "--",.semi] t)

def catchHead (ts : Tokens) : Option (Kind × Tokens) := do
  let (k,t) ← kind (← take [.word "assert",.dot,.word "throws",.lp] ts)
  return (k,← take [.comma,.word "function",.lp,.rp,.lc] t)

def sameHead (t : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "sameValue",.lp] t

def expected (t : Tokens) : Option (Atom × Tokens) := do
  let (b,t) ← atom (← take [.comma] t)
  return (b,← assertionEnd t)

def statement (ts : Tokens) : Option (Statement × Tokens) := do
  if let some t := sameHead ts then
    let (a,t) ← atom t
    let (b,t) ← expected t
    return (.same a b,t)
  if let some (k,t) := catchHead ts then
    let directive := take [.word "use strict",.semi] t
    let (e,t) ← op (directive.getD t)
    return (.raises k directive.isSome e,← assertionEnd (← take [.rc] t))
  let (e,t) ← op ts
  return (.effect e,t)

def statements : Nat → Reader (List Statement)
  | 0,_ => none
  | n+1,t => do
    if let some rest := take [.rc] t then return ([],rest)
    let (c,t) ← statement t
    let (cs,t) ← statements n t
    return (c::cs,t)

def entry (ts : Tokens) : Option (Entry × Tokens) := do
  let (x,t) ← name (← take [.word "with",.lp] ts)
  if let some tail := take [.eq] t then
    let (obj,t) ← objectLiteral tail
    return (.assign x obj,← take [.rp,.lc] t)
  let record := take [.dot,.word "proxy"] t
  return (.variableRef x record.isSome,← take [.rp,.lc] (record.getD t))

def block (ts : Tokens) : Option (Block × Tokens) := do
  let (first,t) ← entry ts
  if let some (second,t) := entry t then
    let (stmt::more,t) ← statements 12 t | none
    return (⟨[first,second],stmt::more⟩,← take [.rc] t)
  let (stmt::more,t) ← statements 12 t | none
  return (⟨[first],stmt::more⟩,t)

def inspect (ts : Tokens) : Option (Inspect × Tokens) := do
  if let some t := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ts then
    let (x,t) ← name t
    let (k,t) ← ProxyOrigin.Read.stringKey (← take [.comma] t)
    return (.absent x k,← take [.rp] t)
  if let some (x,t) := name ts then
    if let some rest := take [.dot] t then
      let (k,t) ← reference rest
      return (.field x k,t)
  let (a,t) ← atom ts
  return (.atom a,t)

def strings : Nat → Reader (List Text)
  | 0,_ => none
  | n+1,t => do
    if let some rest := take [.rb] t then return ([],rest)
    let (v,t) ← string t
    if let some rest := take [.rb] t then return ([v],rest)
    let (vs,t) ← strings n (← take [.comma] t)
    return (v::vs,t)
end Read
end JsProof.Test262.ProxyWith
