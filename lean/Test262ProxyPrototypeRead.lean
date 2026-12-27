import Test262ProxyPrototypeTerms

/-!
The reader covers all declarations, operations and assertions. An omitted
semicolon is accepted only immediately before the closing brace of a
throw-check callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name assertionEnd)

def handler (ts : Tokens) : Option (Registration × Tokens) := do
  if let some t := take [.lc] ts then
    let (v,t) ← methods 5 [] t
    return (.fresh v,t)
  let (x,t) ← name ts
  return (.existing x,t)

def trapGetter (ts : Tokens) : Option (Expr × Tokens) := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc,.comma] ts
  let (k,t) ← ProxyOrigin.Read.stringKey t
  let m ← [Method.get,.set,.extensible,.prevent].find? (fun m => decide (k = key m.name))
  let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
  let t ← ProxyOrigin.Read.raiseTest t
  return (.handler m,← take [.rc,.rp] t)

def request (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (x,t) := name ts then
    let (ctor,t) ← name (← take [.word "instanceof"] t)
    return (.instanceOf x ctor,t)
  let (head,t) ← word ts
  guard (head == "Object" || head == "Reflect")
  let (x,t) ← property (← take [.dot] t)
  let method ← Method.ofName x
  let (owner,t) ← term (← take [.lp] t)
  if let .set := method then
    let (v,t) ← term (← take [.comma] t)
    return (.request ⟨head == "Reflect",method,owner,some v⟩,← take [.rp] t)
  return (.request ⟨head == "Reflect",method,owner,none⟩,← take [.rp] t)

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.word "new",.word "Proxy",.lp] ts then
    let (target,t) ← term t
    let (h,t) ← handler (← take [.comma] t)
    return (.proxy target h,← take [.rp] t)
  if let some e := trapGetter ts then return e
  if let some e := request ts then return e
  let (a,t) ← term ts
  return (.data a,t)

def throws (ts : Tokens) : Option (Command × Tokens) := do
  let (name,t) ← word ts
  let kind ← match name with
    | "TypeError" => some Kind.typeError
    | "Test262Error" => some Kind.testError
    | _ => none
  let t ← take [.comma] t
  let t ← match take [.word "function",.lp,.rp,.lc] t with
    | some rest => some rest
    | none => do
      let t ← take [.lp,.rp] t
      ProxyOrigin.Read.sameLine t
      take [.arrow,.lc] t
  let (e,t) ← request t
  let t ← take [.rc] ((take [.semi] t).getD t)
  return (.raises kind e,← assertionEnd t)

def assertion (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.dot,.word "throws",.lp] ts then return ← throws t
  if let some t := take [.dot,.word "sameValue",.lp] ts then
    let (e,t) ← expr t
    let (rhs,t) ← term (← take [.comma] t)
    return (.same e rhs,← assertionEnd t)
  let t ← take [.lp] ts
  let neg := take [.bang] t
  let (e,t) ← expr (neg.getD t)
  if neg.isSome then
    match e with
    | .instanceOf .. => none  -- !x instanceof C parses as (!x) instanceof C.
    | _ => pure ()
  return (.truth neg.isSome e,← assertionEnd t)

def command (ts : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert"] ts then return ← assertion t
  if let some t := take [.word "function"] ts then
    let (x,t) ← name t
    return (.function x,← take [.lp,.rp,.lc,.rc] t)
  let decl := take [.word "var"] ts
  if let some t := decl then
    if let some (xs,rest) := ProxyCall.Read.cells 12 t then return (.reserve xs,rest)
  if let some (x,t) := name (decl.getD ts) then
    if let some rest := take [.eq] t then
      let (e,t) ← expr rest
      return (.save decl.isSome x e,← take [.semi] t)
  guard decl.isNone
  let (e,t) ← request ts
  return (.run e,← take [.semi] t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (c,t) ← command ts
    return c::(← commands fuel t)
end Read

def parse (ts : Tokens) : Option Program := do
  return ⟨← Read.commands 64 ts⟩
end JsProof.Test262.ProxyPrototype
