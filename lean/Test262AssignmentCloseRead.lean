import ObjectAssignmentClose
import Test262CompoundAccess
import Test262BindingIterator

/-!
Parse the exact iterator and assignment bodies. Accept a throwing
initializer or setter and either a throwing getter or a dense array
of potential return methods. Preserve newline-sensitive productions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment
open CompoundAccess (require_eq)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Trigger where
  | initializer
  | setter
  deriving Repr, Lean.ToExpr

inductive Term where
  | primitive (datum : Datum)
  | symbol
  | object
  deriving Repr, Lean.ToExpr

inductive Test where
  | getter (reason : Text) (expected : Nat)
  | methods (items : List Term)
  deriving Repr, Lean.ToExpr

structure Program where
  trigger : Trigger
  test : Test
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine stringKey)

def raise (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] t
  sameLine t
  take [.word "new",.word "MyError",.lp,.rp,.semi,.rc] t

def trigger (t : Tokens) : Option (Trigger × Tokens) := do
  let t ← take [.word "function",.word "MyError",.lp,.rp,.lc,.rc] t
  if let some t := take [.word "function",.word "thrower",.lp,.rp,.lc] t then
    return (.initializer,← raise t)
  let t ← take [.word "var",.word "target",.eq,.lc,.word "set",.word "a",.lp,.word "v",
    .rp,.lc] t
  return (.setter,← take [.rc,.semi] (← raise t))

def item (t : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.lc,.rc] t then return (.object,t)
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  let (.primitive d,t) ← ObjectBox.Read.literal t | none
  return (.primitive d,t)

def items : Nat → Tokens → Option (List Term × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (term,t) ← item t
    if let some t := take [.rb] t then return ([term],t)
    let (tail,t) ← items n (← take [.comma] t)
    return (term::tail,t)

def iterator (t : Tokens) : Option (String × Tokens) := do
  let (id,t) ← if let some t := take [.word "var",.word "iterator"] t then
      pure ("iterator",t)
    else do pure ("iterable",← take [.word "var",.word "iterable"] t)
  let t ← take [.eq,.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,.word "return"] t
  sameLine t
  let t ← take [.word "this",.semi,.rc,.comma,.word "next",.lp,.rp,.lc,.word "return"] t
  sameLine t
  return (id,← take [.lc,.word "done",.colon,.word "false",.rc,.semi,.rc,.comma] t)

def test (kind : Trigger) (id : String) (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.semi,.word "assert",.dot,.word "throws",.lp,.word "MyError",.comma,
    .word "function",.lp,.rp,.lc] t
  let t ← match kind with
    | .initializer => take [.word "var",.word "a",.semi,.lp,.lb,.word "a",.eq,
        .word "thrower",.lp,.rp] t
    | .setter => take [.lp,.lb,.word "target",.dot,.word "a"] t
  take [.rb,.eq,.word id,.rp,.semi,.rc,.rp,.semi] t

def read (t : Tokens) : Option Program := do
  let (kind,t) ← trigger t
  if let some t := take [.word "for",.lp,.word "var",.word "returnMethod",.word "of",.lb] t then
    let (values,t) ← items 12 t
    let (id,t) ← iterator (← take [.rp,.lc] t)
    let t ← test kind id (← take [.word "return",.colon,.word "returnMethod",.comma] t)
    let [] ← take [.rc] t | none
    return ⟨kind,.methods values⟩
  let (id,t) ← iterator (← take [.word "var",.word "returnGetterCalled",.eq,.number 0,.semi] t)
  let t ← take [.word "get",.word "return",.lp,.rp,.lc,.word "returnGetterCalled",
    .word "+=",.number 1,.semi,.word "throw"] t
  sameLine t
  let (.string reason,t) ← stringKey t | none
  let t ← test kind id (← take [.semi,.rc] t)
  let ⟨.number n,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "returnGetterCalled",.comma] t | none
  let [] ← take [.rp,.semi] t | none
  guard (n ≤ 9007199254740991)
  return ⟨kind,.getter reason n⟩
end Read

abbrev parse := Read.read
end JsProof.Test262.AssignmentClose
