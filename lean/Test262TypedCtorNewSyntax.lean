import Test262TypedCtorProtoRead
import Test262TypedCallbackRead

/-!
Read the argument preparation and all assertions separately. The
direct helper visits only the passthrough factory. The full helper
can create fixed and length-tracking views from the same expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Size where
  | bytes (n : Nat)
  | units (n : Nat)
  deriving Repr, Lean.ToExpr

structure Buffer where
  shared : Bool
  size : Size
  deriving Repr, Lean.ToExpr

inductive Source where
  | empty
  | buffer (b : Buffer)
  | count (n : Nat)
  | record (a b c : Datum)
  | list (via : Bool) (cells : Column)
  | copy (src : Element) (closed : Bool)
  deriving Repr, Lean.ToExpr

inductive Post where
  | extensible
  | items (cells : Column)
  | shape (length : Nat) (aliases : Bool) (cells : Option Column)
  deriving Repr, Lean.ToExpr

inductive Actual where
  | omitted | buffer (b : Buffer) | count (n : Nat) | infinity
  | record | madeEmpty | typed (n : Nat)
  deriving Repr, Lean.ToExpr

inductive Action where
  | allocate (arg : Source) (expected : Post)
  | reject (arg : Actual)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  via : Bool
  steps : List Action
  deriving Repr, Lean.ToExpr

namespace Read

def ctor (x : String) : Parts := binding x ++ [.word "new",.word "TA",.lp]

def helper : Reader (Family × Bool) := fun t => do
  if let some (f,t) := TypedCtorProto.Read.family t then return ((f,false),t)
  let (f,t) ← TypedCallback.Read.family t
  return ((f,true),t)

def closed (via : Bool) (t : Tokens) : Option Unit := do
  let [] ← take (if via then [.rc,.rp,.semi] else ending) t | none

def openTest (x : String) (t : Tokens) : Option Tokens := do
  finish (← take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp,.word x,.rp] t)

def item (x : String) (index : Nat) : Reader Datum := fun t => do
  let t ← take (same ++ [.word x,.lb,.decimal index,.rb,.comma]) t
  let (value,t) ← datum t
  return (value,← finish t)

def items (x : String) (i : Nat) : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    let some (v,t') := item x i t | return ([],t)
    let (rest,t) ← items x (i+1) n t'
    return (v::rest,t)

def shape (x : String) (through : Option String) : Reader Post := fun t => do
  let len : Parts := [.word x,.dot,.word "length"]
  let count ← if let some t := take (binding "length" ++ len ++ [.semi]) t then
      take (same ++ [.word "length",.comma]) t
    else take (same ++ len ++ [.comma]) t
  let (n,t) ← nat count
  let t ← finish t
  let t ← match through with
    | some b => do finish (← take (same ++ [.word x,.dot,.word "buffer",.comma,.word b]) t)
    | none => pure t
  let (xs,t) ← items x 0 17 t
  let t ← finish (← take (same ++ [.word x,.dot,.word "constructor",.comma,.word "TA"]) t)
  let t ← finish (← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,
    .rp,.comma,.word "TA",.dot,.word "prototype"]) t)
  return (.shape n through.isSome (if xs.isEmpty then none else some xs),t)

def backing (name : String) (bpe : Bool) : Reader Buffer := fun t => do
  let (label,t) ← word (← take (binding name ++ [.word "new"]) t)
  guard (label = "ArrayBuffer" ∨ label = "SharedArrayBuffer")
  let t ← take [.lp] t
  let (size,t) ← if let some t := take [.word "bpe",.word "*"] t then do
      guard bpe
      let (n,t) ← nat t
      pure (Size.units n,t)
    else if let some t := take [.word "TA",.dot,.word "BYTES_PER_ELEMENT"] t then
      pure (.units 1,t)
    else do
      let (n,t) ← nat t
      pure (.bytes n,t)
  return (⟨label == "SharedArrayBuffer",size⟩,← take [.rp,.semi] t)

def buffers (buf x : String) : Reader Action := fun t => do
  let (b,t) ← backing buf true t
  let t ← take (ctor x ++ [.word buf,.rp,.semi]) t
  let (post,t) ← shape x (some buf) t
  return (.allocate (.buffer b) post,t)

def fail (arg : Parts) (t : Tokens) : Option Tokens := do
  finish (← take (raises "TypeError" ++ [.word "TA",.lp] ++ arg ++ [.rp,.semi,.rc]) t)

def numeric (f : Family) (d : Datum) := match d with
  | .number _ => decide (f = Family.numeric)
  | .big _ => decide (f = Family.big)
  | _ => false

def literals (f : Family) : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (v,t) ← datum t
    guard (numeric f v)
    if let some t := take [.rb] t then return ([v],t)
    let (xs,t) ← literals f n (← take [.comma] t)
    return (v::xs,t)

def record : Reader Source := fun t => do
  let (a,t) ← datum (← take (binding "obj" ++ [.lc,.str (ascii "0"),.colon]) t)
  let (b,t) ← datum (← take [.comma,.str (ascii "1"),.colon] t)
  let (c,t) ← datum (← take [.comma,.str (ascii "2"),.colon] t)
  return (.record a b c,← take [.comma,.word "length",.colon,.decimal 3,.rc,.semi] t)

def donor (name : String) : Reader Element := fun t => do
  let (s,t) ← word (← take (binding name ++ [.word "new"]) t)
  let k ← match s with
    | "Int8Array" => some Element.int8
    | "BigInt64Array" => some Element.bigInt64
    | _ => none
  return (k,← take [.lp,.rp,.semi] t)

inductive Setup where
  | plain
  | object (arg : Source)
  | donors (a b : Element)
  deriving Repr

def setup : Reader Setup := fun t => do
  if let some (arg,t) := record t then return (.object arg,t)
  if let some t := take (binding "obj" ++ [.lb]) t then
    let (xs,t) ← literals .numeric 17 t
    return (.object (.list false xs),← take [.semi] t)
  if let some (k,t) := donor "typedArraySample1" t then
    let (j,t) ← donor "typedArraySample2" t
    let t ← take [.word "Object",.dot,.word "preventExtensions",.lp,
      .word "typedArraySample2",.rp,.semi] t
    return (.donors k j,t)
  return (.plain,t)

end Read
end JsProof.Test262.TypedCtorNew
