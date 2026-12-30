import Test262PromiseDictionarySyntax
import Test262GeneratorMetaRealm

/-!
Read the static resolver accessor and forwarding call, or a constructor returning a particular thenable. The two observations are made immediately after the combinator call and before the first job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryResolver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

structure Trial where
  left : Nat
  right : Nat
  hidden : Nat
  deriving Repr, Lean.ToExpr

inductive Case where
  | native (trial : Trial)
  | custom (replacement : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  op : Variant
  site : Case
  a : Nat
  b : Nat
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take sameLine message)
open PromiseDictionary.Read (call invoke)
open GeneratorMeta (ascii)

def letZero (name : String) := take [.word "var",.word name,.eq,.number 0,.semi]
def increment (name : String) := take [.word name,.addEq,.number 1,.semi]

def check (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.comma] ts | none
  return (n,← message t)

def getter (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word "originalResolve",.eq,.word "Promise",
    .dot,.word "resolve",.semi] ts
  let t ← letZero "callCount" (← letZero "getCount" ts)
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Promise",.comma,
    .str (ascii "resolve"),.comma,.lc,.word "configurable",.colon,.word "true",
    .comma,.word "get",.colon,.word "function",.lp,.rp,.lc] t
  let t ← take [.word "return"] (← increment "getCount" t)
  guard (sameLine t)
  let t ← take [.word "function",.lp,.rp,.lc] t
  let t ← take [.word "return"] (← increment "callCount" t)
  guard (sameLine t)
  take [.word "originalResolve",.dot,.word "apply",.lp,.word "Promise",.comma,
    .word "arguments",.rp,.semi,.rc,.semi,.rc,.rc,.rp,.semi] t

def observed (ts : Tokens) : Option Program := do
  let ⟨.number x,_⟩::t ← take [.word "var",.word "input",.eq,.lc,
    .word "first",.colon] (← getter ts) | none
  let ⟨.number y,_⟩::t ← take [.comma,.word "second",.colon] t | none
  let ⟨.number z,_⟩::t ← take [.rc,.semi,.word "Object",.dot,.word "defineProperty",.lp,
    .word "input",.comma,.str (ascii "hidden"),.comma,.lc,.word "value",.colon] t | none
  let (v,t) ← invoke (← take [.comma,.word "enumerable",.colon,.word "false",.rc,.rp,.semi] t)
  let (a,t) ← check "getCount" (← take [.word "input",.rp,.semi] t)
  let (b,[]) ← check "callCount" t | none
  return ⟨v,.native ⟨x,y,z⟩,a,b⟩

def thenable (stem : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word (stem ++ "Thenable"),.eq,.lc,.word "then",.colon,
    .word "function",.lp,.rp,.lc] ts
  take [.rc,.rc,.semi] (← increment (stem ++ "CallCount") t)

def chosen (ts : Tokens) : Option Program := do
  let t ← letZero "returnedCallCount" (← letZero "originalCallCount" ts)
  let t ← take [.word "function",.word "Constructor",.lp,.word "executor",.rp,.lc,
    .word "executor",.lp,.word "function",.lp,.rp,.lc,.rc,.comma,
    .word "function",.lp,.rp,.lc,.rc,.rp,.semi,.rc] t
  let t ← take [.word "Constructor",.dot,.word "resolve",.eq,
    .word "function",.lp,.rp,.lc,.word "return"] t
  guard (sameLine t)
  let ⟨.word x,_⟩::t := t | none
  guard (x = "returnedThenable" ∨ x = "originalThenable")
  let t ← thenable "original" (← take [.semi,.rc,.semi] t)
  let (v,t) ← call (← thenable "returned" t)
  let t ← take [.word "Constructor",.comma,.lc,.word "key",.colon,
    .word "originalThenable",.rc,.rp,.semi] t
  let (a,t) ← check "originalCallCount" t
  let (b,[]) ← check "returnedCallCount" t | none
  return ⟨v,.custom (x == "returnedThenable"),a,b⟩

end Read

def parse (ts : Tokens) := Read.observed ts <|> Read.chosen ts
end JsProof.Test262.PromiseDictionaryResolver
