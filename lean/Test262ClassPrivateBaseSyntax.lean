import Test262ClassPrivateOrderSyntax
import NumberPrecision

/-!
Private member reads and writes through Function.prototype.call.
The receiver remains primitive in a strict method. The assertions
bind both the thrown constructor and every observed counter value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateBase
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := ClassPrivateOrder.lexAll
abbrev World := Classes.Store

inductive Input where
  | data (d : Datum)
  | symbol (description : Text)
  deriving Repr, Lean.ToExpr

structure Query where
  receiver : Input
  value : Option Datum
  count : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  initial : Nat
  stored : Nat
  write : Bool
  calls : List Query
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ClassDefault.Read (natural same)
open ObjectBox.Read (assertionEnd literal)

def increment (t : Tokens) : Option Tokens := do
  let t ← take [.word "count"] t
  sameLine t
  take [.increment,.semi] t

def decl (t : Tokens) : Option (Nat × Nat × Bool × Tokens) := do
  let (start,t) ← natural (← take [.word "let",.word "count",.eq] t)
  let (field,t) ← natural (← take [.semi,.word "class",.word "C",.lc,.word "#",.word "p",.eq] t)
  let t ← take [.semi,.word "method",.lp] t
  let param := take [.word "v"] t
  let t ← increment (← take [.rp,.lc] (param.getD t))
  let t ← increment (← take [.word "try",.lc] t)
  let t ← take [.word "this",.dot,.word "#",.word "p"] t
  let t ← if param.isSome then take [.eq,.word "v"] t else some t
  let t ← increment (← take [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] t)
  let t ← take [.word "if",.lp,.word "e",.word "instanceof",.word "TypeError",.rp,.lc,.word "throw"] t
  sameLine t
  return (start,field,param.isSome,
    ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rc,.rc] t)

def input (t : Tokens) : Option (Input × Tokens) := do
  if let some t := take [.word "Symbol",.lp] t then
    let (.string description,t) ← stringKey t | none
    return (.symbol description,← take [.rp] t)
  let (.primitive d,t) ← literal t | none
  return (.data d,t)

def arg (write : Bool) (t : Tokens) : Option (Option Datum × Tokens) := do
  if write then
    let (.primitive v,t) ← literal (← take [.comma] t) | none
    return (some v,t)
  return (none,t)

def query (write : Bool) (t : Tokens) : Option (Query × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,.lp,.rp] t
  sameLine t
  let t ← take [.arrow,.lc,.word "new",.word "C",.lp,.rp,.dot,.word "method",
      .dot,.word "call",.lp] t
  let (receiver,t) ← input t
  let (value,t) ← arg write t
  let t ← assertionEnd (← take [.rp,.semi,.rc] t)
  let (expected,t) ← natural (← take [.word "count",.comma] (← same t))
  return (⟨receiver,value,expected⟩,← assertionEnd t)

def queries (write : Bool) : Nat → Tokens → Option (List Query)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (q,t) ← query write t
    return q::(← queries write n t)
end Read

def parse (t : Tokens) : Option Program := do
  let (start,stored,write,t) ← Read.decl t
  let checks ← Read.queries write 12 t
  guard (!checks.isEmpty)
  return ⟨start,stored,write,checks⟩
end JsProof.Test262.ClassPrivateBase
