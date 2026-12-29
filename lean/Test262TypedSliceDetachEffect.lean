import Test262TypedSliceDetachSyntax

/-!
Read the constructor effect and preserve the pivot of the strict-equality
conditional. The two numeric scripts use opposite pivots. A line break
between return and its expression changes the returned value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family)
open TypedCallback (Parts)
open TypedCallback.Read (nat family increment finish raises same)
open TypedSpecies.Read (ctor species speciesKey box)
open KeyedTable.Read (take Reader)
open Assignments (ascii)

abbrev Tokens := TypedCallback.Tokens
def lexAll := TypedCallback.lexAll

namespace Read

def counter : Reader Nat := fun t => do
  let (n,t) ← nat (← take (same ++ [.word "counter",.comma]) t)
  return (n,← finish t)

def make (arg : KeyedTable.Read.Atom) : Parts :=
  [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,arg,.rp,.rp,.semi]

def start (n : Nat) : Parts := [.word "sample",.eq] ++ make (.decimal n)
def fn : Parts := [.eq,.word "function",.lp,.word "count",.rp,.lc]
def given (t : Tokens) : Option Tokens := do
  let t ← take [.word "return"] t
  let ⟨_,_,false⟩::_ := t | none
  return t

def effect (obj : String) (t : Tokens) : Option Tokens := do
  increment "counter" (← take [.word "$DETACHBUFFER",.lp,.word obj,.dot,.word "buffer",.rp,.semi] t)

def other : Reader Hook := fun t => do
  let ⟨.equal true false,_,_⟩::t ← take [.word "TA"] t | none
  if let some t := take [.word "BigInt64Array",.word "?",.word "BigUint64Array",
      .colon,.word "BigInt64Array",.semi] t then return (.other .bigInt64 .bigUint64,t)
  if let some t := take [.word "Int8Array",.word "?",.word "Int16Array",
      .colon,.word "Int8Array",.semi] t then return (.other .int8 .int16,t)
  return (.other .int16 .int8,← take [.word "Int16Array",.word "?",.word "Int8Array",
    .colon,.word "Int16Array",.semi] t)

def direct : Reader Hook := fun t => do
  if let some t := take ([.word "var"] ++ start 1 ++ box ++ species ++ fn ++
      [.word "var",.word "other",.eq]) t then
    let (h,t) ← other t
    let t ← given (← effect "sample" t)
    return (h,← take [.word "new",.word "other",.lp,.word "count",.rp,.semi,.rc,.semi] t)
  let t ← take ([.word "let"] ++ start 1) t
  if let some t := take (TypedSpecies.Read.builder ++ [.word "sample",.comma,
      .str (ascii "constructor"),.comma,.lc,.word "get",.lp,.rp,.lc]) t then
    return (.getter,← take [.rc,.rc,.rp,.semi] (← effect "sample" t))
  let t ← take (box ++ species ++ fn) t
  if let some t := take [.word "let",.word "other",.eq,.word "new",.word "TA",
      .lp,.word "count",.rp,.semi] t then
    return (.result,← take [.word "other",.semi,.rc,.semi] (← given (← effect "other" t)))
  return (.same,← take (make (.word "count") ++ [.rc,.semi]) (← given (← effect "sample" t)))

def holder (flip : Bool) : Parts := [.word "let",.word "sample",.comma,.word "result",.comma]
  ++ (if flip then [.word "Other",.comma] else []) ++
  [.word "other",.semi,.word "let",.word "ctor",.eq,.lc,.rc,.semi,.word "ctor",.lb]
  ++ speciesKey ++ [.rb] ++ fn

def record : Reader Hook := fun t => do
  if let some t := take (holder true ++ [.word "Other",.eq]) t then
    let (h,t) ← other t
    let t ← take [.word "other",.eq,.word "new",.word "Other",.lp,.word "count",.rp,.semi]
      (← effect "sample" t)
    return (h,← take [.word "other",.semi,.rc,.semi] (← given t))
  let t ← take ([.word "other",.eq] ++ make (.word "count"))
    (← effect "sample" (← take (holder false) t))
  return (.same,← take [.word "other",.semi,.rc,.semi] (← given t))

end Read
end JsProof.Test262.TypedSliceDetach
