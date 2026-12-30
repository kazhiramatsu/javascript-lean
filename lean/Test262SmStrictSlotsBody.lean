import Test262SmStrictSlotsRead

/-!
Parse complete eval programs and retain every mutable descriptor flag. These indexed arguments come from a function without formals, so no write needs a parameter map synchronization step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSlots
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open SmStrictWrites (Store calls hooks props deletion pureExpr)

structure Flags where
  writable1 : Bool
  configurable2 : Bool
  writable3 : Bool
  configurable3 : Bool

inductive Subject where
  | function (arity : Nat)
  | args (flags : Flags)

inductive Action where
  | length (rhs : Nat)
  | prototype
  | update (i rhs : Nat)
  | erase (i : Nat)

structure Query where
  strict : Bool
  source : Subject
  action : Action

def attr (name : String) (t : Tokens) : Option (Bool × Tokens) := do booleanToken (← take [.word name,.colon] t)

def descriptor (i : Nat) (t : Tokens) := take [.comma,.number i,.colon,.lc] t

def index (t : Tokens) : Option (Nat × Tokens) := do
  let (i,t) ← numberToken (← take [.word "arguments",.lb] t)
  guard (decide (i < 4))
  pure (i,← take [.rb] t)

def op (t : Tokens) : Option (Action × Tokens) := do
  if let some tail := take [.word "delete"] t then
    let (i,u) ← index tail
    return (.erase i,u)
  let (i,t) ← index t
  let (n,t) ← numberToken (← take [.eq] t)
  pure (.update i n,t)

def functionOp (t : Tokens) : Option (Action × Tokens) := do
  if let some u := take [.word "delete",.word "f",.dot,.word "prototype"] t then
    return (.prototype,u)
  let (n,t) ← numberToken (← take [.word "f",.dot,.word "length",.eq] t)
  pure (.length n,← take [.semi,.word "f",.dot,.word "length"] t)

def shape (f : Factory) : SmStrictSyntax.Shape Query := fun strict ts => do
  match f with
  | .returned n =>
    let t ← take [.word "var",.word "f",.eq,.word "fn",.lp,.rp,.semi] ts
    let (a,t) ← functionOp t
    let [] ← finish t | none
    pure ⟨strict,.function n,a⟩
  | .argument .. =>
    let t ← take [.lp,.word "function",.word "f",.lp,.rp,.lc,.word "Object",.dot,
      .word "defineProperties",.lp,.word "arguments",.comma,.lc] ts
    let (w,t) ← booleanToken (← take [.number 1,.colon,.lc,.word "writable",.colon] t)
    let (c,t) ← attr "configurable" (← descriptor 2 (← take [.rc] t))
    let (u,t) ← attr "writable" (← descriptor 3 (← take [.rc] t))
    let (v,t) ← attr "configurable" (← take [.comma] t)
    let t ← take [.rc,.rc,.rp,.semi,.word "return"] t
    let (a,t) ← op (← take [.lp] (← tight t))
    let t ← take [.rp,.semi,.rc,.rp,.lp,.number 0,.comma,.number 1,.comma,.number 2,
      .comma,.number 3,.rp] t
    let [] ← finish t | none
    pure ⟨strict,.args ⟨w,c,u,v⟩,a⟩

end JsProof.Test262.SmStrictSlots
