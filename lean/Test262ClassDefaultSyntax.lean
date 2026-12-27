import ObjectDefaultDerived
import Test262SuperCallsRun
import Test262SuperPoisonArray

/-!
A sequence of closed Script declarations, constructions and observations.
Class names, bindings, argument values and expected observations remain
separate. An absent derived constructor is distinct from explicit super.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Body where
  | empty
  | capture (keepThis : Bool)
  | field (prop : String)
  | pair
  | giveObj
  | count
  | inside (owner : String)
  deriving Repr, Lean.ToExpr

def Body.arity : Body → Nat
  | .field _ => 1
  | .pair => 2
  | _ => 0

inductive Forward where
  | default
  | first
  | sum
  | literal (vs : List V)
  deriving Repr, Lean.ToExpr

def Forward.arity : Forward → Nat
  | .first => 1
  | .sum => 2
  | _ => 0

inductive Declaration where
  | base (body : Body)
  | derived (parent : String) (forward : Forward)
  deriving Repr, Lean.ToExpr

inductive Term where
  | value (v : V)
  | binding (x : String)
  | property (x : String) (key : Key)
  | constructor (owner : String)
  | typeof (name : String)
  | prototypeOf (name : String) (prototype : Bool)
  | comparePrototype (name owner : String)
  | member (x owner : String)
  deriving Repr, Lean.ToExpr

inductive InitValue where
  | empty
  | ordinary
  | number (n : Nat)
  | array (n : Nat)
  | descriptor (name : String) (prototype : Bool)
  | bound (target : String) (args : List V)
  deriving Repr, Lean.ToExpr

inductive Command where
  | define (name : String) (code : Declaration)
  | variable (name : String) (init : InitValue)
  | poison (message : Text)
  | reset (n : Nat)
  | construct (save : Option String) (name : String) (args : List V)
  | callError (name : String) (args : Option (List V))
  | observe (lhs rhs : Term)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)

def className (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (["A","B","C","D","D2","E","F","Base","Derived","Base1","Base2","Base3",
    "Subclass","Subclass1","Subclass2","Subclass3"].contains x)
  return (x,t)

def localName (t : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word t
  guard (["args","that","calls","count","c","desc","descr","arr","obj","object","f",
    "s","s1","s2","s3","s2prime","ss2","ss3","instance"].contains x)
  return (x,t)

def name (t : Tokens) := className t <|> localName t
def source (t : Tokens) := name t <|> do
  let (x,t) ← word t
  guard (["Object","Function"].contains x)
  return (x,t)

def natural : Reader Nat
  | ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def argument (t : Tokens) : Option (V × Tokens) := do
  let (n,t) ← natural t
  if let some t := take [.minus] t then
    let (m,t) ← natural t
    let .normal v ← Compound.compute .sub (num n) (num m) | none
    return (v,t)
  return (num n,t)

def args : Nat → Tokens → Option (List V × Tokens)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rp] t then return ([],t)
    let (v,t) ← argument t
    if let some t := take [.rp] t then return ([v],t)
    let (rest,t) ← args fuel (← take [.comma] t)
    return (v::rest,t)

def call (t : Tokens) := do args 6 (← take [.lp] t)
def same := take [.word "assert",.dot,.word "sameValue",.lp]

def postfixIncrement (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word name] t
  sameLine t
  take [.increment,.semi] t

def baseBodyCore (t : Tokens) : Option (Body × Tokens) := do
  if let some t := take [.word "x",.comma,.word "y",.rp,.lc,.word "this",.dot,.word "x",
      .eq,.word "x",.semi,.word "this",.dot,.word "y",.eq,.word "y",.semi] t then
    return (Body.pair,t)
  if let some t := take [.word "x",.rp,.lc,.word "this",.dot,.word "foobar",.eq,
      .word "x",.semi] t then return (.field "foobar",t)
  if let some t := take [.word "value",.rp,.lc,.word "this",.dot,.word "value",.eq,
      .word "value",.semi] t then return (.field "value",t)
  let t ← take [.rp,.lc] t
  if let some t := take [.word "return"] t then
    sameLine t
    return (.giveObj,← take [.word "obj",.semi] t)
  if let some t := postfixIncrement "calls" t then return (.count,t)
  if let some t := same t then
    let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "this",.rp,.comma] t
    let (owner,t) ← className t
    let t ← ObjectBox.Read.assertionEnd (← take [.dot,.word "prototype"] t)
    return (.inside owner,← postfixIncrement "count" t)
  let saveThis := take [.word "that",.eq,.word "this",.semi] t
  if let some t := take [.word "args",.eq,.word "arguments",.semi] (saveThis.getD t) then
    return (.capture saveThis.isSome,t)
  return (.empty,t)

def baseBody (t : Tokens) : Option (Body × Tokens) := do
  if let some t := take [.rc] t then return (.empty,t)
  let t ← take [.word "constructor",.lp] t
  let (body,t) ← baseBodyCore t
  return (body,← take [.rc,.rc] t)

def derivedBodyCore (t : Tokens) : Option (Forward × Tokens) := do
  if let some t := take [.word "x",.rp,.lc,.word "super",.lp,.word "x",.rp] t then
    return (Forward.first,t)
  if let some t := take [.word "x",.comma,.word "y",.rp,.lc,.word "super",.lp,
      .word "x",.plus,.word "y",.rp] t then return (.sum,t)
  let (vs,t) ← call (← take [.rp,.lc,.word "super"] t)
  return (.literal vs,t)

def derivedBody (t : Tokens) : Option (Forward × Tokens) := do
  if let some t := take [.rc] t then return (.default,t)
  let t ← take [.word "constructor",.lp] t
  let (forward,t) ← derivedBodyCore t
  return (forward,← take [.semi,.rc,.rc] t)

def definition (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← className (← take [.word "class"] t)
  if let some t := take [.word "extends"] t then
    let (parent,t) ← className t
    let (forward,t) ← derivedBody (← take [.lc] t)
    return (.define x (.derived parent forward),(take [.semi] t).getD t)
  let (body,t) ← baseBody (← take [.lc] t)
  return (.define x (.base body),(take [.semi] t).getD t)

def expression (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← className (← take [.word "var"] t)
  let t ← take [.eq,.word "class"] t
  let t := (take [.word x] t).getD t
  let (body,t) ← baseBody (← take [.lc] t)
  let .empty := body | none
  return (.define x (.base body),← ObjectBox.Read.endStatement t)

end Read
end JsProof.Test262.ClassDefault
