import Test262KeyedRequestSyntax

/-!
Only explicit callback forms are read. Parameter checks distinguish
ordinary callbacks and arrows. A return separated by a line terminator
from its expression cannot enter this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRequest
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

namespace Read
open KeyedTable.Read (Reader take word text datum)

def change : Reader Write := fun t => do
  let (x,t) ← name t
  let (k,t) ← leaf (← take [.dot,.word "set",.lp] t)
  let (v,t) ← leaf (← take [.comma] t)
  return (⟨x,k,v⟩,← take [.rp] t)

def done : Reader End := fun t => do
  if let some t := throwing t then return (.raises,t)
  let (d,t) ← datum (← take [.word "return"] t)
  return (.emit d,← close t)

def plain : Reader Body := fun t => do
  if let some (w,t) := change t then
    if let some t := close t then return (.plain (some w) (.emit .undef),t)
    let (last,t) ← done (← take [.semi] t)
    return (.plain (some w) last,t)
  let (last,t) ← done t
  return (.plain none last,t)

def probe (x : String) : Reader Body := fun t => do
  let (self,t) ← expected (← take [.word "this"] (← assertion t))
  let (n,t) ← expected (← take [.word x,.dot,.word "length"] (← assertion t))
  let t ← take [.word x,.lb,.decimal 0,.rb,.comma] (← assertion t)
  let (v,t) ← leaf t
  if let .localVar y := v then guard (decide (x ≠ y))
  return (.probe self n v,← close (← take [.rp] t))

def callback : Reader Body := fun t => do
  if let some t := take [.lp,.rp,.arrow] t then
    if let some t := take [.lc] t then return ← plain t
    let (d,t) ← datum t
    return (.plain none (.emit d),t)
  let t ← take [.word "function",.lp] t
  if let some t := take [.word "..."] t then
    let (x,t) ← name t
    return ← probe x (← take [.rp,.lc] t)
  let t ← take [.rp,.lc] t
  probe "arguments" t <|> plain t

def arg : Reader Argument := fun t => do
  if let some (b,t) := callback t then return (.inlineFn b,t)
  let (v,t) ← leaf t
  return (.value v,t)

def counted : Reader Body := fun t => do
  let (x,t) ← name t
  let (.number delta,t) ← datum (← take [.word "+="] t) | none
  return (.countThrow x delta,← throwing (← take [.semi] t))

def declaration : Reader Cmd := fun t => do
  let (x,t) ← name (← take [.word "function"] t)
  let t ← take [.lp,.rp,.lc] t
  let (b,t) ← counted t <|> plain t
  return (.define x b,(take [.semi] t).getD t)

def insert (x : String) : Reader Expr := fun t => do
  let (op,t) ← KeyedInsert.Read.operation t
  let (k,t) ← leaf (← take [.lp] t)
  if let some t := take [.rp] t then
    return (.insert ⟨x,op,k,.value (.literal .undef)⟩,t)
  let (a,t) ← arg (← take [.comma] t)
  return (.insert ⟨x,op,k,a⟩,← take [.rp] t)

def method (x : String) : Reader Expr := fun t => do
  if let some t := take [.word "size"] t then return (.method x ⟨.size,none,[]⟩,t)
  let (m,t) ← word t
  let b ← KeyedTable.Read.method m
  guard ([Keyed.Method.has,.get,.set].contains b)
  let (k,t) ← leaf (← take [.lp] t)
  if b = .set then
    let (v,t) ← leaf (← take [.comma] t)
    return (.method x ⟨.set,none,[k,v]⟩,← take [.rp] t)
  return (.method x ⟨b,none,[k]⟩,← take [.rp] t)

def invoked : Reader Expr := fun t => do
  let (x,t) ← name t
  let t ← take [.dot] t
  insert x t <|> method x t

def expr : Reader Expr := fun t => do
  if let some (e,t) := invoked t then return (e,t)
  let (v,t) ← base t
  return (.base v,t)

end Read
end JsProof.Test262.KeyedRequest
