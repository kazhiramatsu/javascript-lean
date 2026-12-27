import ObjectKeyedConstructorLaws
import Test262KeyedScan

/-!
One fixed iterator factory, optional throwing override and zero or more
updates of a lexical payload. A constructor test always checks an
exception. The absence of a return method is explicit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedConstructor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable (Brand Leaf)

abbrev Tokens := KeyedTable.Tokens
def lexAll := KeyedScan.lexAll

inductive ErrorName where
  | type | test | error | user
  deriving Repr, Lean.ToExpr, DecidableEq

inductive OnReturn where
  | missing | count | fail (e : ErrorName)
  deriving Repr, Lean.ToExpr

structure Pair where
  first : Text
  second : Text
  index : Nat
  error : ErrorName
  deriving Repr, Lean.ToExpr

inductive Next where
  | fail (e : ErrorName)
  | getter (e : ErrorName)
  | now (v : Leaf)
  | variableItem
  | pair
  deriving Repr, Lean.ToExpr

inductive Factory where
  | blank
  | undefined
  | custom (body : Next) (finish : OnReturn)
  deriving Repr, Lean.ToExpr

structure Setup where
  source : Factory
  pair : Option Pair := none
  patch : Option (Brand × ErrorName) := none
  deriving Repr, Lean.ToExpr

structure Exercise where
  arg : Option Leaf
  brand : Brand
  expected : ErrorName
  count : Option Nat
  deriving Repr, Lean.ToExpr

inductive Cmd where
  | begin (setup : Setup)
  | test (e : Exercise)
  deriving Repr, Lean.ToExpr

structure Program where
  body : List Cmd
  deriving Repr, Lean.ToExpr

def Program.helper (_ : Program) := false

namespace Read
open KeyedTable.Read (Reader take word text)

def errorName (user : Bool) : Reader ErrorName := fun t => do
  let (x,t) ← word t
  match x with
  | "TypeError" => return (.type,t)
  | "Test262Error" => return (.test,t)
  | "Error" => return (.error,t)
  | "MyError" => guard user;return (.user,t)
  | _ => none

def thrown (user : Bool) : Reader ErrorName := fun t => do
  let (e,t) ← errorName user (← take [.word "throw",.word "new"] t)
  let t ← take [.lp] t
  let t := match text t with | some (_,ts) => ts | _ => t
  return (e,← take [.rp,.semi,.rc] t)

def mutableLeaf : Reader Leaf := fun t => do
  let (x,t) ← KeyedTable.Read.leaf t
  match x with
  | .literal _ | .symbol _ | .intern _ | .wellKnown _ => return (x,t)
  | _ => none

def declared : Reader Pair := fun t => do
  let (x,t) ← text (← take [.word "var",.word "item",.eq,.lb] t)
  let (y,t) ← text (← take [.comma] t)
  let t ← take [.rb,.semi,.word "Object",.dot,.word "defineProperty",.lp,
    .word "item",.comma] t
  let ⟨.decimal n,_,_⟩::t := t | none
  guard (decide (n < 2))
  let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
  let (e,t) ← thrown false t
  return (⟨x,y,n,e⟩,← take [.rc,.rp,.semi] t)

def nextBody (user pair dynamic : Bool) : Reader Next := fun t => do
  if let some (e,t) := thrown user t then return (.fail e,t)
  let t ← take [.word "return",.lc] t
  let rest := [.comma,.word "done",.colon,.word "false",.rc,.semi,.rc]
  if let some t := take [.word "get",.word "value",.lp,.rp,.lc] t then
    let (e,t) ← thrown user t
    return (.getter e,← take rest t)
  let t ← take [.word "value",.colon] t
  if let some t := take [.word "item"] t then
    guard pair
    return (.pair,← take rest t)
  if let some t := take [.word "nextItem"] t then
    guard dynamic
    return (.variableItem,← take rest t)
  if let some t := take [.lb,.rb] t then return (.now .emptyArray,← take rest t)
  let (x,t) ← mutableLeaf t
  return (.now x,← take rest t)

def onReturn (user counter : Bool) : Reader OnReturn := fun t => do
  if (take [.comma] t).isNone then return (.missing,t)
  let t ← take [.comma,.word "return",.colon,.word "function",.lp,.rp,.lc] t
  if let some (e,t) := thrown user t then return (.fail e,t)
  guard counter
  let t ← take [.word "count"] t
  let t ← KeyedScan.postfixInc t <|> take [.word "+=",.decimal 1] t
  return (.count,← take [.semi,.rc] t)
end Read
end JsProof.Test262.KeyedConstructor
