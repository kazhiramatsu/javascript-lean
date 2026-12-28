import Test262TypedCtorNewSyntax
import ObjectTypedRegionLaws
import ObjectTypedEntry

/-!
Constructor calls with ArrayBuffer or SharedArrayBuffer. Keep the
presence of each argument, user conversion and assertion independent.
Match declarations and references with a fixed, disjoint vocabulary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Argument where
  | missing | undef
  | number (n : Number)
  | units (n : Nat)
  | symbol | throwing | detach (width : Bool)
  deriving Repr, Lean.ToExpr

structure Backing where
  shared : Bool
  size : Size
  resizable : Bool
  deriving Repr, Lean.ToExpr

structure Call where
  offset : Argument
  count : Argument
  deriving Repr, Lean.ToExpr

inductive Name where
  | typeError | rangeError | testError
  deriving Repr, Lean.ToExpr

inductive Claim where
  | rejects (e : Name)
  | length (n : Nat)
  | offset (n : Number)
  | buffer
  deriving Repr, Lean.ToExpr

structure Check where
  call : Call
  claim : Claim
  deriving Repr, Lean.ToExpr

inductive Body where
  | window (backing : Backing) (gone : Bool) (steps : List Check)
  | sizes (pairs : List (TypedArrays.Entry.First × Name))
  | prototype (expected : Name)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  wide : Bool
  body : Body
  deriving Repr, Lean.ToExpr

namespace Read

structure Env where
  unit : Option String := none
  length : Option Nat := none
  backing : Option Backing := none
  value : Option (String × Argument) := none
  localBuffer : Bool := false
  gone : Bool := false

def times (e : Env) : Reader Size := fun t => do
  if let some (n,t) := nat t then
    if let some t := take [.word "*"] t then
      let unit ← e.unit
      return (.units n,← take [.word unit] t)
    return (.bytes n,t)
  let unit ← e.unit
  let t ← take [.word unit] t
  let some t := take [.word "*"] t | return (.units 1,t)
  if let some t := take [.word "length",.word "*"] t then
    let m ← e.length
    let (n,t) ← nat t
    return (.units (m*n),t)
  let (n,t) ← nat t
  return (.units n,t)

def block (e : Env) : Reader Backing := fun t => do
  let (ctor,t) ← word (← take [.word "new"] t)
  guard (ctor = "ArrayBuffer" ∨ ctor = "SharedArrayBuffer")
  let (n,t) ← times e (← take [.lp] t)
  if let some t := take [.comma,.lc,.word "maxByteLength",.colon] t then
    guard (ctor = "ArrayBuffer")
    let unit ← e.unit
    let .units 1 := n | none
    return (⟨false,n,true⟩,← take [.word unit,.rc,.rp] t)
  return (⟨ctor == "SharedArrayBuffer",n,false⟩,← take [.rp] t)

def thrower : Parts := [.word "throw",.word "new",.word "Test262Error",.lp,.rp,.semi]
def detach : Parts := [.word "$DETACHBUFFER",.lp,.word "buffer",.rp,.semi]

def value (inside : Bool) (e : Env) : Reader Argument := fun t => do
  if let some t := take [.word "Symbol",.lp,.str (ascii "1"),.rp] t then
    return (.symbol,t)
  let t ← take [.lc,.word "valueOf"] t
  let t ← match take [.colon] t with
    | some t => take simple t
    | none => take [.lp,.rp,.lc] t
  if let some t := take (thrower ++ [.rc,.rc]) t then return (.throwing,t)
  guard (inside && e.localBuffer && !e.gone)
  let t ← take (detach ++ [.word "return"]) t
  if let some t := take [.decimal 1,.semi,.rc,.rc] t then return (.detach false,t)
  let unit ← e.unit
  return (.detach true,← take [.word unit,.semi,.rc,.rc] t)

def declare (inside : Bool) (e : Env) : Reader Env := fun t => do
  if let some t := take detach t then
    guard (inside && !e.gone && e.localBuffer)
    return ({e with gone := true},t)
  let (x,t) ← word (← take [.word "var"] t)
  let t ← take [.eq] t
  if x = "offset" ∨ x = "bpe" ∨ x = "BPE" then
    guard (inside && e.unit.isNone)
    return ({e with unit := some x},← take [.word "TA",.dot,.word "BYTES_PER_ELEMENT",.semi] t)
  if x = "buffer" then
    guard e.backing.isNone
    let (b,t) ← block e t
    return ({e with backing := some b, localBuffer := inside},← take [.semi] t)
  if x = "length" then
    guard (inside && e.length.isNone && !e.value.any (fun v => v.1 == x))
    if let some (n,t) := nat t then
      return ({e with length := some n},← take [.semi] t)
  guard (x = "byteOffset" ∨ x = "len" ∨ x = "s" ∨ x = "length")
  guard e.value.isNone
  let (a,t) ← value inside e t
  return ({e with value := some (x,a)},← take [.semi] t)

def setup (inside : Bool) (e : Env) : Nat → Reader Env
  | 0,_ => none
  | n+1,t => do
    let some (e,t') := declare inside e t | return (e,t)
    setup inside e n t'

def argument (e : Env) : Reader Argument := fun t => do
  if let some (.units n,t) := times e t then return (.units n,t)
  if let some (v,t) := KeyedTable.Read.number t then return (.number v,t)
  if let some t := take [.word "undefined"] t then return (.undef,t)
  if let some (x,a) := e.value then
    if let some t := take [.word x] t then return (a,t)
  if let some n := e.length then
    if let some t := take [.word "length"] t then return (.number (.ofNat n),t)
  none

def args (e : Env) : Reader Call := fun t => do
  let some t := take [.comma] t | return (⟨.missing,.missing⟩,t)
  let (x,t) ← argument e t
  let some t := take [.comma] t | return (⟨x,.missing⟩,t)
  let (n,t) ← argument e t
  return (⟨x,n⟩,t)

end Read
end JsProof.Test262.TypedCtorBuffer
