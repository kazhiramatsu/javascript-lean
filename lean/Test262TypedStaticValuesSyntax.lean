import ObjectTypedStaticAgreement
import Test262TypedStaticGate
import Test262TypedColumn
import Test262TypedCtorNewObserve
import ObjectIteratorIndexedData
import Test262ObjectBoxNumbers

/-!
Read ordinary object keys and array elisions before creating any
constructor or mapper. Dense items and iterable input both preserve
the distinction between a source expression and expected results.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValues
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)


abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Source where
  | array (entries : List (Option V))
  | ordinary (keys : List (Text × V)) (length : Nat)
  | getter (length : Nat)
  | items (args : List V)
  deriving Repr, Lean.ToExpr

def Source.method : Source → Method
  | .items _ => .ofItems
  | _ => .from

def Source.size : Source → Nat
  | .items xs => xs.length
  | .array xs => xs.length
  | .ordinary _ n | .getter n => n

inductive Mapper where
  | absent | times (factor : Datum) | throwing
  deriving Repr, Lean.ToExpr

inductive Group where
  | direct (f : Family) | floats | integers
  deriving Repr, Lean.ToExpr

def Group.big : Group → Bool
  | .direct .big => true
  | _ => false

def Group.members (half : Bool) : Group → List Element
  | .direct f => f.elements half
  | .floats => TypedArrayFamily.floats half
  | .integers => TypedArrayFamily.integers

def Group.factories (flags : Features) : Group → List Factory
  | .direct _ => flags.direct
  | _ => flags.factories

inductive Claim where
  | values (items : Column) (prototype : Bool) (calls : Option Nat)
  | raises (test : Bool)
  deriving Repr, Lean.ToExpr

structure Batch where
  g : Group
  input : Source
  custom : Bool
  mapper : Mapper
  claim : Claim
  deriving Repr, Lean.ToExpr

abbrev Program := List Batch

structure Setup where
  input : Option Source := none
  symbol : Bool := false
  mapper : Mapper := .absent

namespace Read

def item (symbol : Bool) : Reader V := fun t => do
  if symbol then
    if let some t := take [.word "s"] t then return (.symbol (TypedStaticGate.symbol+1),t)
  let (x,t) ← datum t
  if let .text _ := x then none
  return (.primitive x,t)

def elements (symbol : Bool) : Nat → Reader (List (Option V))
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    if let some t := take [.comma] t then
      let (xs,t) ← elements symbol n t
      return (none::xs,t)
    let (v,t) ← item symbol t
    if let some t := take [.rb] t then return ([some v],t)
    let (xs,t) ← elements symbol n (← take [.comma] t)
    return (some v::xs,t)

def array (symbol : Bool) : Reader Source := fun t => do
  let (xs,t) ← elements symbol 11 (← take [.lb] t)
  return (.array xs,t)

def args (symbol : Bool) : Nat → Reader (List V)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rp] t then return ([],t)
    let (v,t) ← item symbol t
    if let some t := take [.rp] t then return ([v],t)
    let (xs,t) ← args symbol n (← take [.comma] t)
    return (v::xs,t)

def keys : Nat → Reader (List (Text × V))
  | 0,_ => none
  | n+1,t => do
    let some (s,t') := text t | return ([],t)
    let [k] := s | none
    guard (48 ≤ k && k < 58)
    let (v,t) ← item false (← take [.colon] t')
    let (xs,t) ← keys n (← take [.comma] t)
    return ((s,v)::xs,t)

def record : Reader Source := fun t => do
  let (xs,t) ← keys 11 (← take [.lc] t)
  let (n,t) ← nat (← take [.word "length",.colon] t)
  guard (n ≤ 10)
  let t ← take [.rc,.semi] t
  if let some t := take ([.word "Object",.dot,.word "defineProperty",.lp,.word "source",.comma,
      .str (ascii "0"),.comma,.lc,.word "get",.lp,.rp,.lc] ++ thrower ++ [.rc,.rc,.rp,.semi]) t then
    guard xs.isEmpty
    return (.getter n,t)
  return (.ordinary xs n,t)

def setup : Reader Setup := fun t => do
  if let some t := take TypedStaticGate.Read.declare t then return ({symbol:=true},t)
  let some t := take (binding "source") t | return ({},t)
  if let some (xs,t) := array false t then return ({input:=some xs},← take [.semi] t)
  let (src,t) ← record t
  let extra := take (binding "mapfn" ++ simple ++ thrower ++ [.rc,.semi]) t
  if let some t := extra then return ({input:=some src,mapper:=.throwing},t)
  return ({input:=some src},t)

def family : Reader (Family × Bool) := fun t => do
  let (name,t) ← word t
  let f ← match name with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some .big
    | _ => none
  let t ← take [.lp,.word "function",.lp,.word "TA"] t
  let maker := take [.comma,.word "makeCtorArg"] t
  return ((f,maker.isSome),← take [.rp,.lc] (maker.getD t))

def close (f : Family) (maker : Bool) : Reader Group := fun t => do
  if !maker then return (.direct f,← take ending t)
  guard (f = .numeric)
  let (name,t) ← word (← take [.rc,.comma] t)
  let g ← match name with
    | "floatArrayConstructors" => some Group.floats
    | "intArrayConstructors" => some .integers
    | _ => none
  return (g,← take [.rp,.semi] t)

end Read
end JsProof.Test262.TypedStaticValues
