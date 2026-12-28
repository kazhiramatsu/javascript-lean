import Test262ResourceBuiltin
import Test262ConstantProbe
import Test262PropertyHelper

/-! The descriptor helper receives either a constructor, the
prototype, or the getter returned by getOwnPropertyDescriptor.
Missing and explicitly false fields in the descriptor are distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceInspect
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key ascii num flag str)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := ResourceStack.lexAll

inductive Part where
  | parent | ctor | tag | symbol | getter | name | length
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expression where
  | literal (v : V)
  | constructor | disposal
  deriving Repr, Lean.ToExpr

structure Fields where
  value : Option Expression := none
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving Repr, Lean.ToExpr

structure Program where
  k : Family
  part : Part
  expected : Fields
  compareAlias : Bool
  deriving Repr, Lean.ToExpr

namespace Parse
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)
open ProxyCall.Read (assertionEnd)

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def verify : List Lexeme := [.word "verifyProperty",.lp]
def holder (k : Family) : List Lexeme := [.word k.name,.dot,.word "prototype"]

def expression (k : Family) (ts : Tokens) : Option (Expression × Tokens) := do
  if let some t := take (holder k ++ [.dot,.word k.dispose]) ts then return (.disposal,t)
  if let some t := take [.word k.name] ts then return (.constructor,t)
  if let some t := take [.number 0] ts then return (.literal (num 0),t)
  let ⟨.str v,_⟩ :: t := ts | none
  return (.literal (.primitive (.text v)),t)

def update (k : Family) (f : Fields) (ts : Tokens) : Option (Fields × Tokens) := do
  let (name,t) ← word ts
  let t ← take [.colon] t
  if name = "value" then
    guard f.value.isNone
    let (v,t) ← expression k t
    return ({f with value := some v},t)
  let (literal,t) ← word t
  guard (literal = "true" ∨ literal = "false")
  let b := some (literal == "true")
  match name with
  | "writable" => guard f.writable.isNone; return ({f with writable := b},t)
  | "enumerable" => guard f.enumerable.isNone; return ({f with enumerable := b},t)
  | "configurable" => guard f.configurable.isNone; return ({f with configurable := b},t)
  | _ => none

def fields (k : Family) : Nat → Fields → Tokens → Option Fields
  | 0,_,_ => none
  | n+1,f,ts => do
    let (next,t) ← update k f ts
    if let some rest := take [.rc,.rp,.semi] t then
      guard rest.isEmpty
      return next
    let t ← take [.comma] t
    if let some rest := take [.rc,.rp,.semi] t then
      guard rest.isEmpty
      return next
    fields k n next t

def descriptor (k : Family) (ts : Tokens) : Option (Part × Tokens) := do
  let t ← take ([.word "var",.word "descriptor",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp] ++ holder k ++
    [.comma,.str (ascii "disposed"),.rp,.semi]) ts
  if let some t := take (same ++ [.word "typeof",.word "descriptor",.dot,.word "get",.comma,
      .str (ascii "function")]) t then
    let t ← assertionEnd t
    let t ← take (same ++ [.word "typeof",.word "descriptor",.dot,.word "set",.comma,
      .str (ascii "undefined")]) t
    return (.getter,← take (verify ++ holder k ++ [.comma,.str (ascii "disposed")]) (← assertionEnd t))
  let path := [Lexeme.word "descriptor",.dot,.word "get"]
  if let some t := take (same ++ path ++ [.dot,.word "name",.comma,.str (ascii "get disposed")]) t then
    return (.name,← take (verify ++ path ++ [.comma,.str (ascii "name")]) (← assertionEnd t))
  return (.length,← take (verify ++ path ++ [.comma,.str (ascii "length")]) t)

def regular (k : Family) (t : Tokens) : Option (Part × Tokens) := do
  if let some t := take (verify ++ [.word k.name,.comma,.str (ascii "prototype")]) t then
    return (.parent,t)
  let t ← take (verify ++ holder k ++ [.comma]) t
  if let some t := take [.str (ascii "constructor")] t then return (.ctor,t)
  let t ← take [.word "Symbol",.dot] t
  if let some t := take [.word "toStringTag"] t then return (.tag,t)
  return (.symbol,← take [.word (disposeSymbol k)] t)

def script (k : Family) (ts : Tokens) : Option Program := do
  let a := take (same ++ holder k ++ [.lb,.word "Symbol",.dot,.word (disposeSymbol k),.rb,
    .comma] ++ holder k ++ [.dot,.word k.dispose]) ts
  let t ← match a with | none => some ts | some t => assertionEnd t
  let (part,t) ← (regular k t <|> descriptor k t)
  guard (a.isNone ∨ part = .symbol)
  let f ← fields k 4 {} (← take [.comma,.lc] t)
  return ⟨k,part,f,a.isSome⟩
end Parse

def parse (ts : Tokens) : Option Program :=
  [Resources.Kind.sync,.async].findSome? fun k => Parse.script k ts

end JsProof.Test262.ResourceInspect
