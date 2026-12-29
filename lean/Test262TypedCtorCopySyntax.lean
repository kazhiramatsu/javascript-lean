import Test262TypedCtorNew
import ObjectTypedTransferClone

/-!
Read explicit, full-source constructor copy trials. Keep helper mode,
conditional source choices, buffer species mutations and assertion
operands. Only the test harness names and fixed local names can resolve.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits address)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedSpeciesDestination (zero zero_filled)
open DataViews (Bytes zeros)
open KeyedTable.Read (take word datum Reader Atom)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open TypedCtorProto.Read (small ending)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Donor where
  | helper
  | fixed
  | other (first second : Element)
  | opposite
  deriving Repr, Lean.ToExpr

inductive Post where
  | shape (count : Nat) (separate : Bool)
  | prototype (isNull : Bool)
  | typeError
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  donor : Donor
  count : Nat
  post : Post
  deriving Repr, Lean.ToExpr

def Program.via (p : Program) : Bool :=
  match p.donor with
  | .helper | .opposite => true
  | _ => false

namespace Read

def newTA (x : String) : Parts :=
  binding "typedArray" ++ [.word "new",.word "TA",.lp,.word x,.rp,.semi]

def notSame : Parts := [.word "assert",.dot,.word "notSameValue",.lp]

def different (x : String) := take (notSame ++
  [.word "typedArray",.comma,.word x,.rp,.semi])

def shape (x : String) (n : Nat) (bound : Bool) : Reader Post := fun t => do
  let t ← take (newTA x) t
  let t ← if bound then different x t else pure t
  let t ← take (same ++ [.word "typedArray",.dot,.word "length",.comma]) t
  let (count,t) ← if bound then do
      pure (n,← take [.word "len"] t)
    else small t
  let t ← finish t
  let t ← if bound then pure t else different x t
  let distinct := take (notSame ++ [.word "typedArray",.dot,.word "buffer",.comma,
      .word x,.dot,.word "buffer",.rp,.semi]) t
  let t ← take (same ++ [.word "typedArray",.dot,.word "constructor",.comma,
    .word "TA",.rp,.semi] ++ same ++ [.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "typedArray",.rp,.comma,.word "TA",.dot,.word "prototype"]) (distinct.getD t)
  return (.shape count distinct.isSome,← finish t)

def species : Reader Post := fun t => do
  let (d,t) ← word (← take (binding "ctor" ++ [.lc,.rc,.semi,.word "sample",.dot,
    .word "buffer",.dot,.word "constructor",.eq,.word "ctor",.semi,.word "ctor",.lb,
    .word "Symbol",.dot,.word "species",.rb,.eq]) t)
  guard (d = "null" ∨ d = "undefined")
  let (x,t) ← word (← take [.semi,.word "var"] t)
  guard (x = "a" ∨ x = "typedArray")
  let t ← take ([.eq,.word "new",.word "TA",.lp,.word "sample",.rp,.semi] ++ same ++
    [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,.dot,.word "buffer",.rp,
      .comma,.word "ArrayBuffer",.dot,.word "prototype"]) t
  return (.prototype (decide (d = "null")),← finish t)

def via (t : Tokens) : Option Program := do
  let (family,t) ← TypedCallback.Read.family t
  let (n,t) ← small (← take (binding "sample" ++ [.word "new",.word "TA",.lp,
    .word "makeCtorArg",.lp]) t)
  let t ← take [.rp,.rp,.semi] t
  let (post,t) ← species t <|> shape "sample" n false t
  TypedCtorNew.Read.closed true t
  return ⟨family,.helper,n,post⟩

def other (t : Tokens) : Option Program := do
  let (.big,t) ← TypedCtorProto.Read.family t | none
  let ⟨.equal true false,_,_⟩::t ← take (binding "OtherCtor" ++ [.word "TA"]) t | none
  let t ← take ([.word "BigInt64Array",.word "?",.word "BigUint64Array",.colon,
    .word "BigInt64Array",.semi] ++ binding "sample" ++
    [.word "new",.word "OtherCtor",.lp,.rp,.semi]) t
  let (post,t) ← species t
  TypedCtorNew.Read.closed false t
  return ⟨.big,.other .bigInt64 .bigUint64,0,post⟩

def fixed (t : Tokens) : Option Program := do
  let (n,t) ← small (← take (binding "len") t)
  let t ← take ([.semi] ++ binding "typedArraySample" ++
    [.word "new",.word "Int8Array",.lp,.word "len",.rp,.semi]) t
  let (.numeric,t) ← TypedCtorProto.Read.family t | none
  let (post,t) ← shape "typedArraySample" n true t
  TypedCtorNew.Read.closed false t
  return ⟨.numeric,.fixed,n,post⟩

def paired (f : Family) (a b : Element) (t : Tokens) : Option Program := do
  let (n,t) ← small (← take (binding "sample1" ++ [.word "new",.word a.name,.lp]) t)
  let t ← take ([.rp,.semi] ++ binding "sample2" ++ [.word "new",.word b.name,.lp,
    .decimal n,.rp,.semi]) t
  let (family,t) ← TypedCtorProto.Read.family t
  guard (family = f)
  let ⟨.equal true false,_,_⟩::t ← take (binding "sample" ++ [.word "TA"]) t | none
  let t ← take [.word a.name,.word "?",.word "sample2",.colon,.word "sample1",.semi] t
  let (post,t) ← shape "sample" n false t
  TypedCtorNew.Read.closed false t
  return ⟨family,.other a b,n,post⟩

def helper (isBig : Bool) : Parts :=
  [.word (if isBig then "testWithBigIntTypedArrayConstructors" else "testWithTypedArrayConstructors"),
   .lp,.word "function",.lp,.word (if isBig then "BTA" else "TA"),
   .comma,.word "makeCtorArg",.rp,.lc]

def mismatch (isBig : Bool) (t : Tokens) : Option Program := do
  let x := if isBig then "bigTypedArray" else "notBigTypedArray"
  let a := if isBig then "BTA" else "TA"
  let b := if isBig then "TA" else "BTA"
  let (n,t) ← small (← take ([.word "var",.word x,.semi] ++ helper isBig ++
    [.word x,.eq,.word "new",.word a,.lp,.word "makeCtorArg",.lp]) t)
  let [] ← take ([.rp,.rp,.semi] ++ helper (!isBig) ++ raises "TypeError" ++
    [.word "new",.word b,.lp,.word x,.rp,.semi,.rc,.rp,.semi,.rc,.rp,.semi,
     .rc,.rp,.semi]) t | none
  return ⟨if isBig then .big else .numeric,.opposite,n,.typeError⟩

end Read

def parse (ts : Tokens) : Option Program :=
  Read.via ts <|> Read.other ts <|> Read.fixed ts <|>
  Read.paired .big .bigInt64 .bigUint64 ts <|> Read.paired .numeric .int8 .int16 ts <|>
  Read.mismatch true ts <|> Read.mismatch false ts
end JsProof.Test262.TypedCtorCopy
