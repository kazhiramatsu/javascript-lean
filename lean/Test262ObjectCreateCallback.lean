import Test262ObjectCreateSyntax

/-!
Callback syntax records the actual receiver test, destination binding and
post-increment threshold. No free expression can precede an expected error.
The strict and ordinary Script variants share these explicitly bound calls.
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

def slot (t : Tokens) : Option (String × Tokens) := do
  -- Not present in assert.js or sta.js. The optional helper profile
  -- rejects this token before parsing because it declares the same name.
  if let some t := take [.word "isEnumerable"] t then return ("isEnumerable",t)
  let (x,t) ← name t
  guard (binding x)
  return (x,t)

def base : Reader Base
  | ⟨.word "Math",_⟩::t => some (.math,t)
  | ⟨.word "JSON",_⟩::t => some (.json,t)
  | ⟨.word "this",_⟩::t => some (.global,t)
  | t => do let (x,t) ← slot t; return (.slot x,t)

def field (t : Tokens) : Option (Key × Tokens) := do
  let (k,t) ← property t
  guard (fieldKey k)
  return (k,t)

def stringField : Reader Key
  | ⟨.str k,_⟩::t => do guard (fieldKey (.string k)); return (.string k,t)
  | _ => none

def dotField (prototype : Bool) (t : Tokens) : Option (Key × Tokens) := do
  let (x,t) ← word (← take [.dot] t)
  guard (fieldName x || (prototype && x == "prototype"))
  return (key x,t)

def afterReturn (t : Tokens) : Option Tokens := do
  let t ← take [.word "return"] t
  sameLine t
  return t

def finish (t : Tokens) : Option Tokens :=
  take [.rc] ((take [.semi] t).getD t)

def setter (param : String) (t : Tokens) : Option (Leaf × Tokens) := do
  let (dest,t) ← slot (← take [.rp,.lc] t)
  guard (dest != param)
  return (.setter dest,← finish (← take [.eq,.word param] t))

def inner (t : Tokens) : Option (Leaf × Tokens) := do
  let t ← take [.lp] t
  if let some (x,t) := name t then return ← setter x t
  let t ← take [.rp,.lc] t
  if let some t := take [.rc] t then return (.empty,t)
  let (v,t) ← literal (← afterReturn t)
  return (.constant v,← finish t)

def identity (t : Tokens) : Option (Identity × Tokens) := do
  if let some t := take [.lp,.word "this",.same] t then
    let (b,t) ← base t
    let allowed : Bool := match b with | .global => false | _ => true
    guard (allowed = true)
    return (.same b,← take [.rp] t)
  if let some t := take [.word "this",.word "instanceof"] t then
    let (ctor,t) ← word t
    guard (["Object","Function","Number","Boolean","Array","String","RegExp","Date"].contains ctor)
    return (.inherits ctor,t)
  let t ← take [.lp,.str ((bytes "[object Arguments]").map Char.toNat),.same,.word "Object",
    .dot,.word "prototype",.dot,.word "toString",.dot,.word "call",.lp,.word "this",.rp,.rp] t
  return (.arguments,t)

def endEmptyObject (t : Tokens) : Option Tokens := do
  finish (← take [.lc,.rc] (← afterReturn t))

def conditionalCounter : Reader Body
  | ⟨.number n,_⟩::t => do
    let (dest,t) ← slot (← take [.same] t)
    sameLine t
    let t ← take [.increment,.rp,.lc,.word "throw"] t
    sameLine t
    let t ← finish (← take [.word "new",.word "RangeError",.lp,.rp] t)
    let t ← endEmptyObject (← take [.word "else",.lc] t)
    return (.counter dest (some n),← take [.rc] t)
  | _ => none

def body (t : Tokens) : Option (Body × Tokens) := do
  let t ← take [.lp] t
  if let some (x,t) := name t then
    if let some t := take [.comma] t then
      let (y,t) ← name t
      guard (x != y)
      let t ← afterReturn (← take [.rp,.lc] t)
      return (.sum,← finish (← take [.word x,.plus,.word y] t))
    let (s,t) ← setter x t
    return (.leaf s,t)
  let t ← take [.rp,.lc] t
  if let some t := take [.rc] t then return (.leaf .empty,t)
  if let some t := afterReturn t then
    if let some t := take [.lc] t then
      let (xs,t) ← fields 8 t
      guard (xs.all (fun pair => fieldKey pair.1))
      return (.descriptor xs,← finish t)
    if let some t := take [.word "function"] t then
      let (s,t) ← inner t
      return (.factory s,← finish t)
    let (v,t) ← literal t
    return (.leaf (.constant v),← finish t)
  if let some t := take [.word "if",.lp] t then return ← conditionalCounter t
  let (x,t) ← slot t
  if let some t := take [.eq] t then
    let (test,t) ← identity t
    return (.observe x test,← endEmptyObject (← take [.semi] t))
  sameLine t
  return (.counter x none,← endEmptyObject (← take [.increment,.semi] t))
end Read
end JsProof.Test262.ObjectCreate
