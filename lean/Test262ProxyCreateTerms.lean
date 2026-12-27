import Test262ProxyCreateSyntax

/-!
Use the shared token boundaries. The additional >= comparison has one
unambiguous whole token, excluded from every identifier position.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
-- No ordinary identifier can represent the comparison token. Reject an
-- overlap at the scanner boundary as well, including future lexer changes.
def ge : Runtime.Lexeme := .word ">="

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'>' :: '=' :: rest => do
    return ⟨ge,line⟩ :: (← scan n false rest)
  | n+1,line,c :: cs => do
    let (part,rest) ← Runtime.Lex.read false line c cs
    match part with
    | .space after => scan n after rest
    | .symbol k =>
      guard (decide (k ≠ ge))
      return ⟨k,line⟩ :: (← scan n false rest)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported proxy creation token"

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (literal primitive sameLine stringKey)

def name (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← ProtoRealm.Read.name ts
  guard (x != "isConstructor")
  return (x,t)

def string : Reader Text
  | ⟨.str s,_⟩ :: t => some (s,t)
  | _ => none

def init (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  return (x,← take [.eq] t)

def ref (ts : Tokens) : Option (Ref × Tokens) := do
  if let some t := take [.word "Proxy"] ts then
    if let some tail := take [.dot,.word "revocable"] t then return (.factory,tail)
    return (.ctor,t)
  let (x,t) ← name ts
  if let some tail := take [.dot,.word "proxy"] t then return (.proxy x,tail)
  if let some tail := take [.dot,.word "revoke"] t then return (.revoke x,tail)
  return (.named x,t)

def object (ts : Tokens) : Option (ObjectExpr × Tokens) := do
  let t ← take [.lc] ts
  if let some rest := take [.rc] t then return (.empty,rest)
  if let some t := take [.word "get",.colon,.word "function",.lp] t then
    let (x,t) ← name t
    let (y,t) ← name (← take [.comma] t)
    guard (x != y)
    let t ← take [.rp,.lc,.word "return"] t
    sameLine t
    let (suffix,t) ← string (← take [.word x,.lb,.word y,.rb,.plus] t)
    return (.append suffix,← take [.semi,.rc,.rc] t)
  let (x,t) ← name t
  guard (x != "__proto__")
  let (v,t) ← string (← take [.colon] t)
  return (.data (key x) v,← take [.rc] t)

def argument (ts : Tokens) : Option (Argument × Tokens) := do
  if let some (v,t) := primitive 0 ts then return (.primitive v,t)
  if let some (o,t) := object ts then return (.object o,t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc] ts then
    return (.object .function,t)
  if let some t := take [.word "eval"] ts then return (.object .indirectEval,t)
  let (r,t) ← ref ts
  return (.object (.reference r),t)

def creation (ts : Tokens) : Option (Creation × Tokens) := do
  let (op,t) ← match take [.word "new",.word "Proxy",.lp] ts with
    | some t => pure (Form.constructor,t)
    | none => do
      let t ← take [.word "Proxy"] ts
      if let some rest := take [.lp] t then pure (Form.call,rest)
      else pure (Form.revocable,← take [.dot,.word "revocable",.lp] t)
  let (a,t) ← argument t
  let (b,t) ← argument (← take [.comma] t)
  let t ← take [.rp] t
  if let .revocable := op then
    if let some rest := take [.dot,.word "revoke"] t then return (⟨.revoker,a,b⟩,rest)
  return (⟨op,a,b⟩,t)

def initExpr (ts : Tokens) : Option (Init × Tokens) := do
  if let some (p,t) := creation ts then return (.create p,t)
  let (v,t) ← object ts
  return (.data v,t)

def message (ts : Tokens) : Option Tokens := do
  if let some rest := take [.rp,.semi] ts then return rest
  let (_,t) ← string (← take [.comma] ts)
  take [.rp,.semi] t

def expected (ts : Tokens) : Option (V × Tokens) := do
  if let some rest := take [.word "Function",.dot,.word "prototype"] ts then
    return (.object GeneratorMeta.functionProto,rest)
  literal ts

def query (kind : ProbeKind) (t : Tokens) : Option (Expression × Tokens) := do
  let (r,t) ← ref t
  return (.inspect kind r,← take [.rp] t)

def prototype (negated : Bool) (ts : Tokens) : Option (Expression × Tokens) := do
  let t ← take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
                .dot,.word "call",.lp] ts
  let (r,t) ← ref t
  return (.inspect (.ownPrototype negated) r,
    ← take [.comma,.str (GeneratorMeta.ascii "prototype"),.rp] t)

def expr (ts : Tokens) : Option (Expression × Tokens) := do
  if let some t := take [.word "typeof"] ts then
    let (r,t) ← ref t
    return (.inspect .typeOf r,t)
  if let some t := take [.word "isConstructor",.lp] ts then return ← query .constructor t
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    return ← query .parent t
  if let some t := take [.word "Object",.dot,.word "isExtensible",.lp] ts then
    return ← query .isExtensible t
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,.word "toString",
                          .dot,.word "call",.lp] ts then return ← query .functionTag t
  if let some t := take [.bang] ts then return ← prototype true t
  if let some pair := prototype false ts then return pair
  if let some (p,t) := creation ts then return (.create p,t)
  if let some t := take [.word "new"] ts then
    let (r,t) ← ref t
    return (.invoke r true,← take [.lp,.rp] t)
  let (r,t) ← ref ts
  if let some tail := take [.lp,.rp] t then return (.invoke r false,tail)
  if let some tail := take [.dot,.word "hasOwnProperty",.lp,
      .str (GeneratorMeta.ascii "prototype"),.rp] t then
    return (.inspect (.ownPrototype false) r,tail)
  let (x,t) ← name (← take [.dot] t)
  return (.read r (key x),t)

end Read
end JsProof.Test262.ProxyCreate
