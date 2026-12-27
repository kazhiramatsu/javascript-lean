import Test262ProxyWithSyntax

/-!
Retain raw directive spelling. An escaped StringLiteral whose value is
"use strict" does not enable strict mode. Neither a newline before a
postfix operator nor a newline after return is erased.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def exactDirective : List Char → Option (List Char)
  | q::'u'::'s'::'e'::' '::'s'::'t'::'r'::'i'::'c'::'t'::r::cs =>
    if (q == '"' || q.toNat == 39) && q == r then some cs else none
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'!'::'='::'='::tail => do
    return ⟨.word "!==",line⟩ :: (← scan fuel false tail)
  | fuel+1,line,'-'::'-'::tail => do
    return ⟨.word "--",line⟩ :: (← scan fuel false tail)
  | fuel+1,line,c::cs => do
    if let some rest := exactDirective (c::cs) then
      return ⟨.word "use strict",line⟩ :: (← scan fuel false rest)
    let (part,rest) ← Runtime.Lex.read false line c cs
    return part.emit line (← scan fuel part.after rest)

def lexAll (text : String) : Result Tokens :=
  match scan (text.utf8ByteSize+1) false (bytes text) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported with token"

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)
open ProxyOrigin.Read (literal sameLine)

def string : Reader Text
  | ⟨.str text,_⟩::t => some (text,t)
  | _ => none

def reference (t : Tokens) : Option (String × Tokens) := do
  if let some r := name t then return r
  let (x,t) ← word t
  guard (["Object","toString"].contains x)
  return (x,t)

def atom (ts : Tokens) : Option (Atom × Tokens) := do
  if let some (v,t) := literal ts then return (.value v,t)
  if let some rest := take [.lc,.rc] ts then return (.empty,rest)
  if let some rest := take [.word "Symbol",.dot,.word "unscopables"] ts then
    return (.unscopables,rest)
  let (x,t) ← reference ts
  return (.name x,t)

def symbolIndex (t : Tokens) : Option Tokens :=
  take [.lb,.word "Symbol",.dot,.word "unscopables",.rb] t

def increment (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name ts
  if let some rest := take [.addEq,.number 1,.semi] t then return (x,rest)
  sameLine t
  return (x,← take [.increment,.semi] t)

def getter (ts : Tokens) : Option (Getter × Tokens) := do
  if let some rest := ProxyOrigin.Read.raiseTest ts then return (.raises,rest)
  let (x,t) ← increment ts
  if let some rest := take [.rc] t then return (.count x,rest)
  if let some rest := take [.word "delete"] t then
    let (y,t) ← name rest
    let (k,t) ← name (← take [.dot] t)
    let t ← take [.semi,.word "return"] t
    sameLine t
    return (.remove x y k,← take [.word "null",.semi,.rc] t)
  let t ← take [.word "return"] t
  sameLine t
  let (k,t) ← name (← take [.lc] t)
  let (toggle,t) ← name (← take [.colon] t)
  return (.flip x k toggle,← take [.eq,.bang,.word toggle,.rc,.semi,.rc] t)

def objectLiteral (ts : Tokens) : Option (Literal × Tokens) := do
  let t ← take [.lc] ts
  if let some rest := take [.rc] t then return ({},rest)
  let (x,t) ← reference t
  let (v,t) ← match take [.colon] t with
    | none => some (Atom.name x,t)
    | some rest => atom rest
  let obj : Literal := {field := some (x,v)}
  if let some rest := take [.rc] t then return (obj,rest)
  let t ← take [.comma] t
  if let some rest := take [.rc] t then return (obj,rest)
  let t ← symbolIndex (← take [.word "get"] t)
  let (g,t) ← getter (← take [.lp,.rp,.lc] t)
  return ({obj with getter := some g},← take [.rc] ((take [.comma] t).getD t))

def source (t : Tokens) : Option (Source × Tokens) := do
  if let some (obj,rest) := objectLiteral t then return (.literal obj,rest)
  let (x,t) ← name t
  return (.name x,t)

def kind (t : Tokens) : Option (Kind × Tokens) := do
  let (x,t) ← word t
  match x with
  | "ReferenceError" => return (.reference,t)
  | "TypeError" => return (.typeError,t)
  | "Test262Error" => return (.testError,t)
  | _ => none
end Read
end JsProof.Test262.ProxyWith
