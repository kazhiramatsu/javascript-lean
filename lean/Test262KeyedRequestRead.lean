import Test262KeyedRequestCallbackRead

/-!
Statement grammar for ordinary and strict-only Scripts. Diagnostic
labels are literals or the unshadowed Error constructor. Read the whole
statement list including any final assertions after an exception.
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
open KeyedTable.Read (Reader take word text datum endStmt)

def label (allowError : Bool) (t : Tokens) : Option Tokens := do
  if let some t := take [.rp] t then return t
  let t ← take [.comma] t
  if let some t := take [.rp] t then return t
  if allowError then
    if let some t := take [.word "Error",.rp] t then return t
  let (_,t) ← text t
  take [.rp] t

def same : Reader Cmd := fun t => do
  let (left,t) ← expr (← assertion t)
  let (right,t) ← expr (← take [.comma] t)
  return (.same left right,← endStmt (← label false t))

def throws : Reader Cmd := fun t => do
  let (e,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let k ← match e with
    | "TypeError" => some Fault.typeError
    | "Error" => some Fault.error
    | _ => none
  let (v,t) ← invoked (← take [.comma,.word "function",.lp,.rp,.lc] t)
  guard v.inserts
  return (.throws k v,← endStmt (← label true (← close t)))

def binding : Reader Cmd := fun t => do
  let (word,t') ← word t
  let (b,t) := match word with
    | "var" | "let" => (KeyedTable.Binding.mutableVar,t')
    | "const" => (.constant,t')
    | _ => (.update,t)
  let (x,t) ← name t
  let (v,t) ← expr (← take [.eq] t)
  return (.bind b x v,← endStmt t)

def effect : Reader Cmd := fun t => do
  let (v,t) ← invoked t
  return (.effect v,← endStmt t)

def command : Reader Cmd := fun t =>
  binding t <|> declaration t <|> effect t <|> same t <|> throws t

def commands : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← command t
    return c::(← commands n t)

end Read

def parse (t : Tokens) : Option Program := do
  let cs ← Read.commands 96 t
  guard (cs.any Cmd.inserts && cs.any Cmd.observes)
  return ⟨cs⟩
end JsProof.Test262.KeyedRequest
