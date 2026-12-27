import Test262CompoundPrivateSyntax

/-!
Read the complete class, the actual private name at each use, the
optional throwing function, new-expression and every assertion. The
shared scanner accepts # only immediately before an identifier.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundPrivate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)

def primitive (ts : Tokens) : Option (Datum × Tokens) := do
  let (.primitive d,t) ← literal ts | none
  return (d,t)

def sentinel (ts : Tokens) : Option (Option Text × Tokens) := do
  if let some t := take [.word "function",.word "doNotCall",.lp,.rp,.lc,.word "throw"] ts then
    sameLine t
    let (.string msg,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t) | none
    return (some msg,← take [.rp,.semi,.rc] t)
  return (none,ts)

def getter (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "get",.word "#",.word "field",.lp,.rp,.lc,.word "return"] ts
  sameLine t
  let (v,t) ← primitive t
  return (v,← take [.semi,.rc] t)

def setter := take [.word "set",.word "#",.word "field",.lp,.word "value",.rp,.lc,.word "this",.dot]

def member (ts : Tokens) : Option (Member × Tokens) := do
  if let some t := take [.word "#",.word "privateMethod",.lp,.rp,.lc,.rc] ts then
    return (.method,t)
  if let some t := take [.word "#",.word "field",.eq] ts then
    let (v,t) ← primitive t
    return (.data v,← take [.semi] t)
  if let some t := take [.word "#",.word "setterCalledWith",.semi] ts then
    let (v,t) ← getter t
    let t ← take [.word "#",.word "setterCalledWith",.eq,.word "value",.semi,.rc] (← setter t)
    return (.capture v,t)
  if let some t := take [.word "setterWasCalled",.eq,.word "false",.semi] ts then
    let (v,t) ← getter t
    let t ← take [.word "setterWasCalled",.eq,.word "true",.semi,.rc] (← setter t)
    return (.signal v,t)
  let (v,t) ← getter ts
  return (.getter v,t)

def helper (name label : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word name,.lp,.rp,.lc,.word "return"] ts
  sameLine t
  take [.word "this",.dot,.word "#",.word label,.semi,.rc] t

def auxiliary (m : Member) (guarded : Bool) (ts : Tokens) : Option Tokens :=
  match m with
  | .data _ => helper "fieldValue" "field" ts
  | .capture _ => helper "setterCalledWithValue" "setterCalledWith" ts
  | .method => if guarded then helper "getPrivateMethodFunctionObject" "privateMethod" ts else some ts
  | _ => some ts

def argument (message : Option Text) (ts : Tokens) : Option (Argument × Tokens) := do
  match message with
  | some msg => return (.forbidden msg,← take [.word "doNotCall",.lp,.rp] ts)
  | none =>
    let (v,t) ← primitive ts
    return (.literal v,t)

def memberCall (name : String) := take [.word "o",.dot,.word name,.lp,.rp]

def same (name : String) (ts : Tokens) : Option Tokens := do
  let t ← memberCall name (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  take [.comma] t

def expected (name : String) (ts : Tokens) : Option (Datum × Tokens) := do
  let (v,t) ← primitive (← same name ts)
  return (v,← assertionEnd t)

def assertion (m : Member) (ts : Tokens) : Option Expect := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
      .comma,.lp,.rp] ts then
    sameLine t
    let t ← memberCall "compoundAssignment" (← take [.arrow] t)
    let [] ← assertionEnd t | none
    return .throws
  if let .method := m then
    let t ← memberCall "getPrivateMethodFunctionObject" (← same "compoundAssignment" ts)
    let [] ← assertionEnd t | none
    return .identity
  let (v,t) ← expected "compoundAssignment" ts
  match m with
  | .getter _ =>
    guard t.isEmpty
    return .value v
  | .signal _ =>
    let t ← take [.word "assert",.lp,.bang,.word "o",.dot,.word "setterWasCalled"] t
    let [] ← assertionEnd t | none
    return .noSetter v
  | .data _ =>
    if t.isEmpty then return .value v
    let (saved,[]) ← expected "fieldValue" t | none
    return .stored v saved
  | .capture _ =>
    let (saved,[]) ← expected "setterCalledWithValue" t | none
    return .stored v saved
  | .method => none
end Read

def parse (ts : Tokens) : Option Program := do
  let (message,t) ← Read.sentinel ts
  let (m,t) ← Read.member (← ProtoRealm.Read.take [.word "class",.word "C",.lc] t)
  let t ← ProtoRealm.Read.take [.word "compoundAssignment",.lp,.rp,.lc,.word "return"] t
  ProxyOrigin.Read.sameLine t
  let t ← ProtoRealm.Read.take [.word "this",.dot,.word "#",.word m.label] t
  let (op,t) ← Compound.Read.operator t
  let (arg,t) ← Read.argument message t
  let t ← Read.auxiliary m message.isSome (← ProtoRealm.Read.take [.semi,.rc] t)
  let t ← ProtoRealm.Read.take [.rc,.word "const",.word "o",.eq,.word "new",
    .word "C",.lp,.rp,.semi] t
  return ⟨m,op,arg,← Read.assertion m t⟩
end JsProof.Test262.CompoundPrivate
