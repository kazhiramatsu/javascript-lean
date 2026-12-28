import Test262IteratorStreamFunctions

/-!
Keep destructuring order and lexical extent in the command. On a
binding pattern both fields are new bindings. An assignment pattern
requires existing writable bindings. The expression statements also
exclude anonymous function declarations and bare object literals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

namespace Read
open IteratorPlan.Read (binding)

def declare : Reader Cmd := fun t => do
  let (code,t) ← body (← take [.word "function",.word "*",.word "g",.lp,.rp,.lc] t)
  return (.define code,t)

def assign : Reader Cmd := fun t => do
  let (how,t) := binding t
  let (x,t) ← named t
  let (e,t) ← expr (← take [.eq] t)
  return (.assign how x e,← take [.semi] t)

def pattern : Reader (Bool × Expr) := fun t => do
  let (first,t) ← word (← take [.lc] t)
  let (second,t) ← word (← take [.comma] t)
  guard ((first == "done" && second == "value") || (first == "value" && second == "done"))
  let (e,t) ← expr (← take [.rc,.eq] t)
  return ((first == "done",e),t)

/-- The extra block-local iterator, when present, is always built from
the no-capture generator and a numeric limit. Its sole use before the
assertions must be the next call on that same binding. -/
def dropLocal : Reader (String × Number) := fun t => do
  let (x,t) ← named t
  guard (x != "done" && x != "value")
  let (n,t) ← limit (← take [.eq,.word "g",.lp,.rp,.dot,.word "drop",.lp] t)
  return ((x,n),← take [.rp,.semi,.word "let"] t)

def destructure : Reader Cmd := fun t => do
  if let some t := take [.word "let"] t then
    let ((first,e),t) ← pattern t
    return (.unpackResult .bind first e,← take [.semi] t)
  if let some t := take [.lc,.word "let"] t then
    let (init,t) := IteratorPlan.Read.optional dropLocal t
    let ((first,e),t) ← pattern t
    if let some (x,_) := init then
      let ⟨.reference y,[.request .next]⟩ := e | none
      guard (x == y)
    let (tests,t) ← checks 8 (← take [.semi] t)
    guard (!tests.isEmpty)
    return (.block init first e tests,← take [.rc] t)
  let ((first,e),t) ← pattern (← take [.lp] t)
  return (.unpackResult .update first e,← take [.rp,.semi] t)

def inspect : Reader Inspect := fun t => do
  if let some t := take [.word "typeof"] t then
    let (e,t) ← expr t
    return (.typeOf e,t)
  if let some (x,u) := named t then
    if let some u := take [.dot,.word "return"] u then
      if (take [.comma] u).isSome then return (.returnProp x,u)
  let (e,t) ← expr t
  return (.expression e,t)

def same : Reader Cmd := fun t => do
  let (actual,t) ← inspect (← checkStart t)
  let (v,t) ← leaf (← take [.comma] t)
  return (.same actual v,← take [.rp,.semi] t)

def compare : Reader Cmd := fun t => do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp] t
  if let some t := take [.word "Array",.dot,.word "from",.lp] t then
    let (e,t) ← expr t
    let (xs,t) ← list leaf (← take [.rp,.comma] t)
    return (.compare true e xs,← take [.rp,.semi] t)
  let (e,t) ← expr t
  let (xs,t) ← list leaf (← take [.comma] t)
  return (.compare false e xs,← take [.rp,.semi] t)

def operation : Reader Expr := fun t => do
  let (e,t) ← expr t
  guard (!e.chain.isEmpty)
  match e.base with
  | .thisCall | .fresh => none
  | _ => return (e,t)

def observe : Reader Cmd := fun t => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] t then
    let (e,t) ← operation t
    return (.observe e true,← take [.semi,.rc,.rp,.semi] t)
  let (e,t) ← operation t
  return (.observe e false,← take [.semi] t)

def drain : Reader Cmd := fun t => do
  let t ← take [.word "for",.lp] t
  let t ← take [.word "let"] t <|> take [.word "const"] t
  let (x,t) ← named t
  let (e,t) ← expr (← take [.word "of"] t)
  return (.drain x e,← take [.rp,.semi] t)

def command : Reader Cmd := fun t =>
  declare t <|> assign t <|> destructure t <|> same t <|>
    compare t <|> observe t <|> drain t

def commands : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← command t
    return c::(← commands n t)

end Read

def Cmd.compares : Cmd → Bool
  | .compare .. => true
  | _ => false

def parse (ts : Tokens) : Option Program := do
  let body ← Read.commands 48 ts
  guard (body.any (fun c => match c with
    | .observe _ true | .compare .. | .same .. | .block .. => true
    | _ => false))
  return ⟨body,body.any Cmd.compares⟩
end JsProof.Test262.IteratorStream
