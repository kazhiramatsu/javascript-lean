import ObjectWeakCleanup
import Test262KeyedTable
import Test262RealmNames

/-!
A single job with ordinary argument evaluation and internal slot
transitions. Public expressions cannot be initialized from the
outcome of a method call, so the slot simulation may be factored out.
Calls in assertions, including calls through detached functions, are
retained as explicit operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

abbrev Tokens := KeyedTable.Tokens
def lexAll := DataViewNumericScan.lexAll

inductive Brand where
  | ref | registry
  deriving Repr, Lean.ToExpr, DecidableEq

def Brand.method : Brand → List Method
  | .ref => [.deref]
  | .registry => [.register,.unregister]

def label : Method → String
  | .deref => "deref"
  | .register => "register"
  | .unregister => "unregister"

def home : Method → Brand
  | .deref => .ref
  | .register | .unregister => .registry

inductive Operand where
  | leaf (v : Leaf)
  | closure
  | decoy (property : Text)
  | ctor (b : Brand)
  | proto (b : Brand)
  | detached (m : Method)
  | weakTable (b : Keyed.Kind)
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | direct (x : String) (m : Method)
  | borrowed (x : String) (receiver : Operand)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | plain (operand : Operand)
  | construct (b : Brand) (withNew : Bool) (arg : Operand)
  | invoke (r : Receiver) (args : List Operand)
  | typeOf (arg : Operand)
  | extensible (x : String)
  | instanceOf (x : String) (b : Brand)
  deriving Repr, Lean.ToExpr

inductive Command where
  | assign (update : Bool) (x : String) (e : Expr)
  | normal (e : Expr)
  | same (positive : Bool) (e : Expr) (expected : Operand)
  | raises (e : Expr)
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .same .. | .raises .. => true
  | _ => false

structure Program where
  body : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open KeyedTable.Read (take word text symbol datum kind Reader)

def brand : Reader Brand := fun t => do
  let (x,t) ← word t
  match x with
  | "WeakRef" => return (.ref,t)
  | "FinalizationRegistry" => return (.registry,t)
  | _ => none

def method : Reader Method := fun t => do
  let (x,t) ← word t
  match x with
  | "register" => return (.register,t)
  | "unregister" => return (.unregister,t)
  | "deref" => return (.deref,t)
  | _ => none

def name : Reader String := fun t => do
  let (x,t) ← word t
  guard (Realm.available x && x != "isConstructor")
  return (x,t)

def intrinsic : Reader Operand := fun t => do
  let (b,t) ← brand t
  if let some t := take [.dot,.word "prototype"] t then
    if let some t := take [.dot] t then
      let (m,t) ← method t
      guard (decide (home m = b))
      return (.detached m,t)
    return (.proto b,t)
  return (.ctor b,t)

def closure : Reader Operand := fun t => do
  let t ← take [.word "function",.lp,.rp,.lc,.rc] t <|> take [.lp,.rp,.arrow,.lc,.rc] t
  return (.closure,t)

def fake : Reader Operand := fun t => do
  let (s,t) ← text (← take [.lc,.lb] t)
  return (.decoy s,← take [.rb,.colon,.lc,.rc,.rc] t)

def table : Reader Operand := fun t => do
  let (b,t) ← kind (← take [.word "new"] t)
  guard b.weak
  return (.weakTable b,← take [.lp,.rp] t)

def object : Reader Operand := fun t => do
  if let some t := take [.lc,.rc] t then return (.leaf .blank,t)
  if let some t := take [.lb,.rb] t then return (.leaf .emptyArray,t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (x,t) ← name t
    return (.leaf (.protoOf x),← take [.rp] t)
  fake t

def leaf : Reader Operand := fun t => do
  if let some (v,t) := datum t then return (.leaf (.literal v),t)
  if let some (x,t) := symbol t then return (.leaf x,t)
  let (x,t) ← name t
  return (.leaf (.localVar x),t)

def operand : Reader Operand := fun t =>
  closure t <|> object t <|> table t <|> intrinsic t <|> leaf t

end Read
end JsProof.Test262.WeakLife
