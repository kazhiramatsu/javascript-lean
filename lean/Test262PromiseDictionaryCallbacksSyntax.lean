import Test262PromiseDictionaryCheck
import Test262PromiseDictionaryRejection

/-!
A small language for synchronous calls from a static resolver's returned thenable. Calls may reuse an earlier function, exercise the paired rejection callback or check an ignored call's return value. Fresh Test262Error allocations and captured local references are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryCallbacks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

inductive Expr where
  | literal (d : Datum)
  | savedError
  | freshError
  deriving Repr, Lean.ToExpr

inductive Target where
  | fulfill | reject | previous
  deriving Repr, Lean.ToExpr

inductive Statement where
  | save
  | call (target : Target) (arg : Expr) (expect : Option Datum)
  deriving Repr, Lean.ToExpr

structure Entry where
  name : String
  both : Bool
  actions : List Statement
  deriving Repr, Lean.ToExpr

structure Relay where
  left : Nat
  right : Nat
  count : Nat
  first : Nat
  second : Nat
  deriving Repr, Lean.ToExpr

inductive Body where
  | delegated (relay : Relay)
  | inline (entries : List Entry) (prior : Option Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  op : Variant
  savedError : Bool
  tests : List PromiseDictionary.Check.Test
  body : Body
  started : Nat
  ended : Nat
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take message sameLine)
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def expression (saved : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (.literal d,t) := PromiseMethod.literal ts then return (.literal d,t)
  if let some t := take [.word "new",.word "Test262Error",.lp,.rp] ts then return (.freshError,t)
  guard saved
  return (.savedError,← take [.word "error"] ts)

def target (prior both : Bool) : Reader Target
  | ⟨.word "onFulfilled",_⟩::ts => some (.fulfill,ts)
  | ⟨.word "onRejected",_⟩::ts => if both then some (.reject,ts) else none
  | ⟨.word "aOnFulfilled",_⟩::ts => if prior then some (.previous,ts) else none
  | _ => none

def equal := take [.word "assert",.dot,.word "sameValue",.lp]

def statement (prior both saved : Bool) (ts : Tokens) : Option (Statement × Tokens) := do
  if let some t := take [.word "aOnFulfilled",.eq,.word "onFulfilled",.semi] ts then
    guard prior
    return (.save,t)
  let assertion := equal ts
  let (callee,t) ← target prior both (assertion.getD ts)
  let (arg,t) ← expression saved (← take [.lp] t)
  let t ← take [.rp] t
  if assertion.isSome then
    let (.literal datum,t) ← PromiseMethod.literal (← take [.comma] t) | none
    return (.call callee arg (some datum),← message t)
  return (.call callee arg none,← take [.semi] t)

def actions (prior both saved : Bool) : Nat → Reader (List Statement)
  | _,⟨.rc,_⟩::⟨.rc,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (item,t) ← statement prior both saved ts
    let (tail,t) ← actions prior both saved n t
    return (item::tail,t)

def entry (prior saved : Bool) : Reader Entry := fun ts => do
  let ⟨.word name,_⟩::ts := ts | none
  guard (["a","b","c","key","first","second"].contains name)
  let t ← take [.colon,.lc,.word "then",.colon,.word "function",.lp,.word "onFulfilled"] ts
  let second := take [.comma,.word "onRejected"] t
  let (items,t) ← actions prior second.isSome saved 5 (← take [.rp,.lc] (second.getD t))
  return (⟨name,second.isSome,items⟩,t)

def entries (prior saved : Bool) : Nat → List String → Reader (List Entry)
  | 0,_,_ => none
  | n+1,used,ts => do
    let (x,t) ← entry prior saved ts
    guard (!used.contains x.name)
    if let some t := take [.rc,.semi] t then return ([x],t)
    let (tail,t) ← entries prior saved n (x.name::used) (← take [.comma] t)
    return (x::tail,t)

def checkpoint (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word name,.comma] (← equal ts) | none
  return (n,← message t)

def bump (name : String) := take [.word name,.addEq,.number 1,.semi]
def counter (name : String) := take [.word "var",.word name,.eq,.number 0,.semi]

end Read
end JsProof.Test262.PromiseDictionaryCallbacks
