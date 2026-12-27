import Test262WithScopeFunctions

/-!
Read the complete Script. The accepted loops have either an explicit
false condition or a var binding over the keys of a named object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take name Reader)
open ProxyOrigin.Read (sameLine)

def command (read : Block) (c : Context) (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some t := expect .semi ts then return (.skip,t)
  if let some t := take [.word "with",.lp] ts then
    let (x,t) ← name t
    let (b,t) ← read c.nested (← take [.rp,.lc] t)
    return (.objectScope x b,t)
  if let some t := take [.word "do",.lc] ts then
    let (b,t) ← read c.loop t
    let t ← take [.word "while",.lp,.word "false",.rp] t
    return (.once b,← finish t)
  if let some t := take [.word "for",.lp,.word "var"] ts then
    let (x,t) ← name t
    let (y,t) ← name (← expect (.word "in") t)
    let (b,t) ← read c.loop (← take [.rp,.lc] t)
    return (.each x y b,t)
  if let some t := take [.word "try",.lc] ts then
    if c.top then
      if let some r := probe t then return r
    let (b,t) ← read c.nested t
    let (x,t) ← catchHead t
    let (h,t) ← read c.nested t
    return (.attempt b x h,t)
  if let some t := take [.word "if",.lp] ts then
    if c.top then
      if let some r := test t then return r
    let (test,t) ← condition t
    let (b,t) ← match expect .lc t with
      | some rest => read c.nested rest
      | none => simple t
    return (.branch test b,t)
  if let some t := expect (.word "throw") ts then
    sameLine t
    let (a,t) ← atom t
    return (.raise a,← finish t)
  if let some t := expect (.word "return") ts then
    guard c.returning
    sameLine t
    let (a,t) ← atom t
    return (.leave a,← finish t)
  if let some t := expect (.word "break") ts then
    guard c.breaking
    return (.stop,← finish t)
  if c.top then
    if let some t := expect (.word "function") ts then
      let (x,t) ← name t
      let (b,t) ← body read t
      return (.declaration x b,t)
    if let some r := same ts then return r
  ordinary read ts

def block : Nat → Block
  | 0,_,_ => none
  | n+1,c,ts => do
    let (a,t) ← command (block n) c ts
    if c.top && t.isEmpty then return (a,[])
    if !c.top then
      if let some rest := expect .rc t then return (a,rest)
    let (b,t) ← block n c t
    return (.seq a b,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (code,[]) ← Read.block 65 {top := true} ts | none
  return ⟨code⟩
end JsProof.Test262.WithScope
