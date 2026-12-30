import Test262IntlConstructionSyntax

/-!
Identify the mutable holder and distinguish direct calls from Object.prototype.toString.call. Receivers created by new retain all arguments in the command syntax. Every action must target the same intrinsic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTag
open Values Objects

open Objects.Intl (Service Request)
abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

inductive Holder where
  | namespaceObject
  | prototype (s : Service)
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Receiver where
  | direct | original | fresh (args : Request)
  deriving Repr, Lean.ToExpr

inductive Action where
  | change (label : Text)
  | remove (asserted : Bool)
  | lookup (expected : Option Text)
  | display (source : Receiver) (expected : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  owner : Holder
  steps : List Action
  deriving Repr, Lean.ToExpr

namespace Read
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message)
open IntlConstruction.Read (service assertion instanceExpr)

def key : List Lexeme := [.word "Symbol",.dot,.word "toStringTag"]

def holder (ts : Tokens) : Option (Holder × Tokens) := do
  if let some (s,t) := service ts then
    return (.prototype s,← take [.dot,.word "prototype"] t)
  return (.namespaceObject,← take [.word "Intl"] ts)

def tagged (ts : Tokens) : Option (Holder × Tokens) := do
  let (x,t) ← holder ts
  return (x,← take ([.lb] ++ key ++ [.rb]) t)

def change (ts : Tokens) : Option (Holder × Action × Tokens) := do
  let (x,t) ← holder (← take [.word "Object",.dot,.word "defineProperty",.lp] ts)
  let ⟨.str label,_⟩::t ← take ([.comma] ++ key ++ [.comma,.lc,.word "value",.colon]) t | none
  return (x,.change label,← take [.rc,.rp,.semi] ((take [.comma] t).getD t))

def remove (ts : Tokens) : Option (Holder × Action × Tokens) := do
  let outer := take [.word "assert",.lp] ts
  let (x,t) ← tagged (← take [.word "delete"] (outer.getD ts))
  let t ← if outer.isSome then message t else take [.semi] t
  return (x,.remove outer.isSome,t)

def lookup (ts : Tokens) : Option (Holder × Action × Tokens) := do
  let (x,t) ← tagged (← take assertion ts)
  let t ← take [.comma] t
  match t with
  | ⟨.str value,_⟩::t => return (x,.lookup (some value),← message t)
  | ⟨.word "undefined",_⟩::t => return (x,.lookup none,← message t)
  | _ => none
end Read
end JsProof.Test262.IntlTag
