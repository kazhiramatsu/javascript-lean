import Test262TypedWith
import Test262TypedTracking

/-!
The harness is part of the source grammar. Ordinary and BigInt branches
have different names. Only passthrough callbacks are admitted. The
standalone Int8Array case has no constructor helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Profile where
  | resize | extend | shrink | draft
  deriving Repr, Lean.ToExpr, DecidableEq

inductive OutcomeClaim where
  | rangeError
  | returned (column : Column)
  | blanks (head : Datum)
  | typeError
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  family : Family
  shape : TypedTracking.Shape
  inIndex : Bool
  index : Datum
  replacement : Datum
  before : Option Column
  after : Option Column
  result : OutcomeClaim
  deriving Repr, Lean.ToExpr

def kinds (area : Profile) (family : Family) (half : Bool) : List Element :=
  if area = .extend then [.int8] else family.elements half

namespace Read

def helper : Reader Family := fun t => do
  let (s,t) ← word t
  let k ← match s with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return (k,← take [.lp] t)

def callback : Parts := [.word "function",.lp,.word "TA",.rp,.lc]

def close : Parts := [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),
  .rb,.rp,.semi]

def width : Parts := [.word "TA",.dot,.word "BYTES_PER_ELEMENT"]
def bytes (n : Nat) : Parts := [.decimal n,.word "*"] ++ width
def size (x : String) : Parts := [.word x,.dot,.word "length"]
def beginBuffer (buffer : String) : Parts :=
  binding buffer ++ [.word "new",.word "ArrayBuffer",.lp]
def maximum : Parts := [.comma,.lc,.word "maxByteLength",.colon]
def endBuffer : Parts := [.rc,.rp,.semi]
def view (x buffer : String) : Parts :=
  binding x ++ [.word "new",.word "TA",.lp,.word buffer,.rp,.semi]
def resize (x : String) : Parts := [.word x,.dot,.word "resize",.lp]
def returnFrom : Parts := [.rp,.semi,.word "return"]
def endHook : Parts := [.semi,.rc,.rc,.semi]
def longMethod (x : String) : Parts :=
  binding x ++ [.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc]
def invoke (x : String) := TypedWith.Read.applyTo x
def shortMethod := TypedWith.Read.method
def pair (index value : String) : Parts := [.word index,.comma,.word value,.rp,.semi]

def withValue : Reader Datum := fun t => do
  let (index,t) ← datum t
  return (index,← take [.comma,.word "value",.rp,.semi] t)

def item (x : String) (i : Nat) : Parts := [.word x,.lb,.decimal i,.rb]

def many : Nat → String → Nat → Reader Column
  | 0,_,_,_ => none
  | n+1,x,i,t => do
    if let some t := take (item x i ++ [.eq]) t then
      let (v,t) ← datum t
      let (rest,t) ← many n x (i+1) (← take [.semi] t)
      return (v::rest,t)
    return ([],t)

def compare : Parts := TypedWith.Read.compare
def slot (x : String) (i : Nat) : Parts := same ++ item x i ++ [.comma]

def values : Nat → String → Nat → Reader Column
  | 0,_,_,_ => none
  | n+1,x,i,t => do
    if let some t := take (slot x i) t then
      let (v,t) ← datum t
      let (rest,t) ← values n x (i+1) (← finish t)
      return (v::rest,t)
    return ([],t)

def column (x : String) : Reader Column := fun t => do
  let (len,t) ← nat (← take (same ++ size x ++ [.comma]) t)
  let (xs,t) ← values 11 x 0 (← finish t)
  guard (len = xs.length)
  return (xs,t)

end Read
end JsProof.Test262.TypedWithResize
