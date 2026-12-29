import Test262IteratorStableSyntax

/-!
Two captured mutable counters. A conversion logs its exact tag, adjusts
the byte length by one, then uses a prefix increment or decrement. For
the bounded grammar omitted semicolons are admitted only before a var
declaration or set call on a fresh line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCastResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Witness View Capacity)
open Resizable (Block)
open KeyedTable.Read (take text word Reader)
open IteratorResize.Read (nat)
open IteratorResizeCallback.Read (compare items)
open Assign (lengthKey indexKey)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

inductive Op where
  | grow | shrink
  deriving DecidableEq, Lean.ToExpr, Repr

def Op.name : Op → String
  | .grow => "grow"
  | .shrink => "shrink"

def Op.counter : Op → String
  | .grow => "growNumber"
  | .shrink => "shrinkNumber"

structure Program where
  size : Nat
  maximum : Nat
  count : Nat
  cells : List Op
  log : List Datum
  result : List Datum
  deriving Lean.ToExpr, Repr

namespace Read

def semi : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | t@(⟨.word "var",_,true⟩::_) | t@(⟨.word "typedArray",_,true⟩::_) => some t
  | _ => none

def binding (s : String) := take [.word "var",.word s,.eq]

def setup : Reader (Nat × Nat) := fun t => do
  let (n,t) ← nat (← take [.word "new",.word "ArrayBuffer",.lp] (← binding "rab" t))
  let (maximum,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← binding "typedArray" (← take [.rc,.rp,.semi] t)
  let t ← take [.word "new",.word "Int8Array",.lp,.word "rab",.rp,.semi] t
  return ((n,maximum),← take [.lb,.rb,.semi] (← binding "log" t))

def conversion (op : Op) (t : Tokens) : Option Tokens := do
  let t ← semi (← take [.decimal 0] (← binding op.counter t))
  let t ← take [.lc,.word "valueOf",.lp,.rp,.lc] (← binding op.name t)
  let t ← take [.word "log",.dot,.word "push",.lp,.str (ascii op.name),.rp,.semi] t
  let t ← take [.word "rab",.dot,.word "resize",.lp,.word "rab",.dot,.word "byteLength"] t
  let t ← take [if op = .grow then .plus else .minus,.decimal 1,.rp,.semi] t
  let t ← take [.word "return",.word (if op = .grow then "--" else "++"),.word op.counter] t
  take [.semi,.rc,.rc,.semi] t

def entries : Nat → Nat → Reader (List Op)
  | 0,_,_ => none
  | fuel+1,i,t => do
    if let some t := take [.rc] t then return ([],t)
    let (name,t) ← word (← take [.decimal i,.colon] t)
    let op ← match name with
      | "grow" => some Op.grow
      | "shrink" => some Op.shrink
      | _ => none
    if let some t := take [.rc] t then return ([op],t)
    let (xs,t) ← entries fuel (i+1) (← take [.comma] t)
    return (op::xs,t)

def source : Reader (Nat × List Op) := fun t => do
  let (n,t) ← nat (← take [.lc,.word "get",.word "length",.lp,.rp,.lc,.word "return"]
    (← binding "array" t))
  let (xs,t) ← entries 10 0 (← take [.semi,.rc,.comma] t)
  return ((n,xs),← semi t)

def assertion (name : String) : Reader (List Datum) := fun t => do
  let (xs,t) ← items 12 (← take [.word name,.comma,.lb] (← compare t))
  return (xs,← take [.rp,.semi] t)

end Read

def parse (t : Tokens) : Option Program := do
  let ((size,maximum),t) ← Read.setup t
  let ((n,xs),t) ← Read.source (← Read.conversion .shrink (← Read.conversion .grow t))
  let t ← take [.word "typedArray",.dot,.word "set",.lp,.word "array",.rp,.semi] t
  let (log,t) ← Read.assertion "log" t
  let (result,[]) ← Read.assertion "typedArray" t | none
  return ⟨size,maximum,n,xs,log,result⟩
end JsProof.Test262.TypedSetCastResize
