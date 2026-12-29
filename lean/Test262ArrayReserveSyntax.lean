import Test262TypedPowerLimitRead

/-!
Each expression retains its power and the signed, post-power adjustment.
The source determines the receiver and both endpoints of every counter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayReserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedPowerLimit.lexAll

inductive Receiver where
  | data | accessor | proxy | guarded
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Method where
  | map | slice | splice | toSorted | toReversed | toSpliced (insert : Bool) | replace
  deriving Repr, Lean.ToExpr, DecidableEq

structure Size where
  power : Nat
  negative : Bool := false
  amount : Nat := 0
  deriving Repr, Lean.ToExpr, DecidableEq

structure Call where
  length : Size
  method : Method
  typeError : Bool
  deriving Repr, Lean.ToExpr

structure Counts where
  cb : Nat := 0
  write : Nat := 0
  deriving Repr, Lean.ToExpr, DecidableEq

structure Script where
  form : Receiver
  before : Counts
  first : Call
  changes : List Call
  final : Counts
  deriving Repr, Lean.ToExpr

namespace Read

def power : Reader Size := fun t => do
  let (e,t) ← nat (← take [.decimal 2,.word "**"] t)
  guard (e ≤ 53)
  if let some t := take [.plus] t then
    let (d,t) ← nat t
    return (⟨e,false,d⟩,t)
  if let some t := take [.minus] t then
    let (d,t) ← nat t
    return (⟨e,true,d⟩,t)
  return (⟨e,false,0⟩,t)

def math : Reader Size := fun t => do
  let (e,t) ← nat (← take [.word "Math",.dot,.word "pow",.lp,.decimal 2,.comma] t)
  guard (e ≤ 53)
  return (⟨e,false,0⟩,← take [.rp] t)

def initCount (x : String) : Reader Nat := fun t => do
  let (i,t) ← nat (← take (binding x) t)
  return (i,← take [.semi] t)

def callback (x : String) (t : Tokens) : Option Tokens := do
  take [.word "function",.lp,.rp,.lc,.word x,.word "+=",.decimal 1,.semi,.rc,.semi]
    (← take (binding "cb") t)

def checkCount (x : String) : Reader Nat := fun t => do
  let (v,t) ← nat (← take [.word x,.comma] (← take same t))
  return (v,← finish t)

def traps (x : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "Proxy",.lp,.word "array",.comma,.lc]
    (← take (binding "proxy") t)
  let t ← take [.word "get",.colon,.word "function",.lp,.word "_",.comma,.word "name",
    .rp,.lc,.word "if",.lp,.word "name"] t
  let ⟨.equal true false,_,_⟩ :: t := t | none
  let t ← take [.str (ascii "length"),.rp,.lc,.word "return",.word "maxLength",.semi,.rc,
    .word "return",.word "array",.lb,.word "name",.rb,.semi,.rc,.comma] t
  take [.word "set",.colon,.word "function",.lp,.rp,.lc,.word x,.word "+=",
    .decimal 1,.semi,.word "return",.word "true",.semi,.rc,.rc,.rp,.semi] t

def define (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc,.comma,
    .str (ascii "length"),.comma,.lc] (← take (binding "obj") t)
  let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return",
    .word "maxLength",.semi,.rc,.comma] t
  take [.word "set",.colon,.word "function",.lp,.rp,.lc,.word "callCount",.word "+=",
    .decimal 1,.semi,.rc,.rc,.rp,.semi] t

def poison (x : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "get",.str (ascii x),.lp,.rp,.lc,.word "throw",.word "new",
    .word "Test262Error",.lp] t
  let (_,t) ← text t
  take [.rp,.semi,.rc,.comma] t

def guardedSize : Reader Size := fun t => do
  let t ← poison "0" (← take [.lc] (← take (binding "arrayLike") t))
  let t ← poison "4294967296" (← poison "4294967295" t)
  let (s,t) ← power (← take [.word "length",.colon] t)
  return (s,← take [.rc,.semi] t)

end Read
end JsProof.Test262.ArrayReserve
