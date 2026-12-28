import ObjectArrayLockedAccess
import ObjectArrayDenseTrace
import Test262IteratorStreamSyntax

/-!
Read ordinary nonextensible-array experiments. Names used for
diagnostics are literal strings only. Array factories represent holes,
empty inputs, the numeric length constructor and an own getter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum Reader)
open Assign (lengthKey indexKey)
open Assignment (Executes)
open Arrays (maxLength lengthDesc)
open Arrays.Locked (Ready Outside)
open Integrity (close)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorStream.lexAll

inductive Factory where
  | literal (items : List (Option Datum))
  | length (n : Nat)
  | accessor (items : List (Option Datum)) (value : Datum)
  deriving Repr, Lean.ToExpr

inductive Proposal where
  | generic | data (value : Datum) | getter (value : Datum)
  deriving Repr, Lean.ToExpr

inductive Action where
  | assign (strict : Bool) (value : Datum)
  | reflect (value result : Datum)
  | define (entries : List Proposal) (result : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  makers : List Factory
  offset : Nat
  last : Nat
  action : Action
  present : Datum
  deriving Repr, Lean.ToExpr

namespace Read

def fresh (name : String) : Parts := [.word "var",.word name,.eq]

def pair : Tokens → Option Tokens := fun t => do
  let (_,t) ← text (← take [.lb] t)
  take [.comma] t

def unsigned : Reader Nat
  | ⟨.decimal n,_,_⟩::t => some (n,t)
  | _ => none

def returning (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.rp,.lc,.word "return"] t
  let ⟨_,_,false⟩::_ := t | none
  return t

def getter : Reader Datum := fun t => do
  let (v,t) ← datum (← returning (← take [.word "get",.colon] t))
  return (v,← take [.semi,.rc] t)

def items : Nat → Reader (List (Option Datum))
  | 0,_ => none
  | n+1,t => do
    if let some rest := take [.rb] t then return ([],rest)
    if let some rest := take [.comma] t then
      let (xs,rest) ← items n rest
      return (none::xs,rest)
    let (x,t) ← datum t
    if let some rest := take [.rb] t then return ([some x],rest)
    let (xs,rest) ← items n (← take [.comma] t)
    return (some x::xs,rest)

def literal (t : Tokens) : Option (List (Option Datum) × Tokens) := do
  items 18 (← take [.lb] t)

def factory : Reader Factory := fun t => do
  let t ← returning (← pair t)
  if let some t := take [.word "new",.word "Array",.lp] t then
    let (n,t) ← unsigned t
    return (.length n,← take [.rp,.semi,.rc,.rb] t)
  if let some (xs,t) := literal t then
    return (.literal xs,← take [.semi,.rc,.rb] t)
  let (xs,t) ← literal (← take [.word "Object",.dot,.word "defineProperty",.lp] t)
  let (v,t) ← getter (← take [.comma,.str [48],.comma,.lc] t)
  return (.accessor xs v,← take [.rc,.rp,.semi,.rc,.rb] t)

def descriptor : Reader Proposal := fun t => do
  let t ← take [.lc] (← pair t)
  if let some t := take [.rc,.rb] t then return (.generic,t)
  if let some t := take [.word "value",.colon] t then
    let (v,t) ← datum t
    return (.data v,← take [.rc,.rb] t)
  let (v,t) ← getter t
  return (.getter v,← take [.rc,.rb] t)

def entries {α : Type} (item : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← item t
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← entries item n (← take [.comma] t)
    return (x::xs,t)

end Read
end JsProof.Test262.ArrayLocked
